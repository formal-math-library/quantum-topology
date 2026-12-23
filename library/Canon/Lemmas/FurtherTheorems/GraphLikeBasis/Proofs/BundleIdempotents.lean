/-
The Jones–Wenzl idempotents of one and of two neighbouring bundles of strands.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.IntegralPaths
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DiagramReading
import Canon.Lemmas.TemperleyLieb.GenericClassification
import Canon.Lemmas.WRT.ChebyshevQInt
import Canon.Lemmas.WRT.IntegralRing

/-!
# Idempotents of bundles of strands

Let `p` be an odd prime and `A` a primitive `2p`-th root of unity.  For `c ≤ p - 2` the Jones–Wenzl
idempotent on `c` strands kills the turnbacks, differs from the straight strands by a combination of
matchings with turnbacks, and has coefficients in `O_p`.  The same holds for the idempotents on two
neighbouring bundles and the turnbacks inside the bundles.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.turnback`: a cap with its cup between two neighbouring strands.

## Main results

* `FurtherTheorems.GraphLikeBasis.capCup_comp_jonesWenzl`
* `FurtherTheorems.GraphLikeBasis.capCup_comp_tensorHom`
* `FurtherTheorems.GraphLikeBasis.jonesWenzl_sub_id_mem`
* `FurtherTheorems.GraphLikeBasis.tensorHom_sub_id_mem`
* `FurtherTheorems.GraphLikeBasis.jonesWenzl_mem_integralHoms`
-/

open CategoryTheory Submodule TemperleyLiebB
open Canon.PlanarMatching (capCup)
open Canon.TL (diagram)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Turnbacks

variable {k : Type*} [CommRing k] {δ : k} {n a b : ℕ}

variable (k δ) in
/-- A cap with its cup between two neighbouring strands. -/
def turnback (r : Fin (n - 1)) : TLCat.obj k δ n ⟶ TLCat.obj k δ n :=
  TL.gen k δ r (by omega)

/-- Caps with their cups are read as such. -/
theorem reading_turnback (r : Fin (n - 1)) :
    reading δ n n (turnback k δ r) = diagram δ (capCup r) := by
  refine (reading_single _ 1 (TL.basis_apply _)).trans ((one_smul _ _).trans (congrArg _ ?_))
  refine (Equiv.eq_symm_apply _).1 (Subtype.ext (funext fun x => ?_))
  show cupCapPartner r _ x = Canon.PlanarMatching.capCupPartner r x
  rcases x with j | j <;> simp only [cupCapPartner, Canon.PlanarMatching.capCupPartner,
    Sum.elim_inl, Sum.elim_inr, Fin.ext_iff] <;> split_ifs <;>
      simp_all [Equiv.swap_apply_def, Fin.ext_iff]

/-- A turnback beside straight strands on the right. -/
theorem turnback_tensorHom_id (r : Fin (a - 1)) :
    tensorHom (turnback k δ r) (𝟙 (TLCat.obj k δ b)) =
      turnback k δ (⟨r, by omega⟩ : Fin (a + b - 1)) := by
  have h := tensorLin_single_single (k := k) (Diagram.cupCap (n := a) r (by omega)) (Diagram.id b)
    1 1
  rw [one_mul, show (Diagram.cupCap (n := a) r (by omega)).tensor (Diagram.id b) =
      Diagram.cupCap r (by omega) from Subtype.ext (funext fun w => ?_)] at h
  · exact (congrArg (tensorLin · _) (TL.basis_apply _)).trans (h.trans (TL.basis_apply _).symm)
  · obtain ⟨w, rfl⟩ := (tensorEquiv a a b b).surjective w
    refine (tensorPartner_apply _ _ w).trans ?_
    rcases w with (j | j) | (j | j) <;>
      simp only [Diagram.cupCap, cupCapPartner, Sum.map_inl, Sum.map_inr, tensorEquiv_inl_inl,
        tensorEquiv_inl_inr, tensorEquiv_inr_inl, tensorEquiv_inr_inr, Fin.val_castAdd,
        Fin.val_natAdd] <;> split_ifs <;> first | rfl | omega

/-- A turnback beside straight strands on the left. -/
theorem id_tensorHom_turnback (r : Fin (b - 1)) :
    tensorHom (𝟙 (TLCat.obj k δ a)) (turnback k δ r) =
      turnback k δ (⟨a + r, by omega⟩ : Fin (a + b - 1)) := by
  have h := tensorLin_single_single (k := k) (Diagram.id a) (Diagram.cupCap (n := b) r (by omega))
    1 1
  rw [one_mul, show (Diagram.id a).tensor (Diagram.cupCap (n := b) r (by omega)) =
      Diagram.cupCap (a + r) (by omega) from Subtype.ext (funext fun w => ?_)] at h
  · exact (congrArg (tensorLin _) (TL.basis_apply _)).trans (h.trans (TL.basis_apply _).symm)
  · obtain ⟨w, rfl⟩ := (tensorEquiv a a b b).surjective w
    refine (tensorPartner_apply _ _ w).trans ?_
    rcases w with (j | j) | (j | j) <;>
      simp only [Diagram.cupCap, cupCapPartner, Sum.map_inl, Sum.map_inr, tensorEquiv_inl_inl,
        tensorEquiv_inl_inr, tensorEquiv_inr_inl, tensorEquiv_inr_inr, Fin.val_castAdd,
        Fin.val_natAdd] <;> split_ifs <;> first | rfl | omega

/-- Two morphisms side by side kill the turnbacks inside their bundles if each of them does. -/
theorem turnback_comp_tensorHom {x : TLCat.obj k δ a ⟶ TLCat.obj k δ a}
    {y : TLCat.obj k δ b ⟶ TLCat.obj k δ b} (hx : ∀ r : Fin (a - 1), turnback k δ r ≫ x = 0)
    (hy : ∀ r : Fin (b - 1), turnback k δ r ≫ y = 0) (r : Fin (a + b - 1))
    (hr : (r : ℕ) + 1 ≠ a) : turnback k δ r ≫ tensorHom x y = 0 := by
  rcases lt_or_gt_of_ne hr with h | h
  · rw [← turnback_tensorHom_id ⟨r, by omega⟩, TemperleyLiebB.tensorHom_comp_tensorHom, hx,
      tensorHom_zero_left]
  · rw [show r = ⟨a + (r - a), by omega⟩ from Fin.ext (by dsimp only; omega),
      ← id_tensorHom_turnback ⟨r - a, by omega⟩, TemperleyLiebB.tensorHom_comp_tensorHom, hy,
      tensorHom_zero_right]

/-- Two morphisms side by side differ from the straight strands by turnbacks inside their bundles if
each of them does. -/
theorem tensorHom_sub_id_mem_span {x : TLCat.obj k δ a ⟶ TLCat.obj k δ a}
    {y : TLCat.obj k δ b ⟶ TLCat.obj k δ b}
    (hx : x - 𝟙 _ ∈ span k {z | ∃ w, ∃ r : Fin (a - 1), w ≫ turnback k δ r = z})
    (hy : y - 𝟙 _ ∈ span k {z | ∃ w, ∃ r : Fin (b - 1), w ≫ turnback k δ r = z}) :
    tensorHom x y - 𝟙 _ ∈ span k {z | ∃ w, ∃ r : Fin (a + b - 1),
      (r : ℕ) + 1 ≠ a ∧ w ≫ turnback k δ r = z} := by
  rw [show tensorHom x y - 𝟙 _ = tensorHom (x - 𝟙 _) y + tensorHom (𝟙 _) (y - 𝟙 _) by
    rw [tensorHom_sub_left, tensorHom_sub_right, tensorHom_id_id]; abel]
  refine add_mem ((span_le (p := comap (IsLinearMap.mk' (tensorHom · y)
      ⟨(tensorHom_add_left · · y), (tensorHom_smul_left · · y)⟩) (span k _))).2 ?_ hx)
    ((span_le (p := comap (IsLinearMap.mk' (tensorHom (𝟙 _))
      ⟨tensorHom_add_right _, (tensorHom_smul_right · _)⟩) (span k _))).2 ?_ hy)
  · rintro _ ⟨w, r, rfl⟩
    refine subset_span ⟨tensorHom w y, ⟨r, by omega⟩, by dsimp only; omega, ?_⟩
    rw [← turnback_tensorHom_id, TemperleyLiebB.tensorHom_comp_tensorHom, Category.comp_id]
    rfl
  · rintro _ ⟨w, r, rfl⟩
    refine subset_span ⟨tensorHom (𝟙 _) w, ⟨a + r, by omega⟩, by dsimp only; omega, ?_⟩
    rw [← id_tensorHom_turnback, TemperleyLiebB.tensorHom_comp_tensorHom, Category.comp_id]
    rfl

/-- The Jones–Wenzl idempotent differs from the straight strands by a combination of diagrams with
turnbacks. -/
theorem sub_id_mem_span {J : TLCat.obj k δ n ⟶ TLCat.obj k δ n} (hJ : J = jonesWenzl k δ n) :
    J - 𝟙 _ ∈ span k {z | ∃ w, ∃ r : Fin (n - 1), w ≫ turnback k δ r = z} := by
  subst hJ
  have h := (TL.basis k δ n).sum_repr (jonesWenzl k δ n)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Diagram.id n)),
    show (TL.basis k δ n).repr _ (Diagram.id n) = 1 from eps_jonesWenzl _ _, one_smul,
    TL.basis_id] at h
  refine (eq_sub_of_add_eq' h : _ = jonesWenzl k δ n - 1) ▸ sum_mem fun D hD => smul_mem _ _ ?_
  obtain ⟨i, hi, x, h⟩ := TL.exists_gen_mul_eq_basis (k := k) (δ := δ) (Finset.ne_of_mem_erase hD)
  exact subset_span ⟨x, ⟨i, by omega⟩, h.symm⟩

/-- Combinations of diagrams with turnbacks are read as such. -/
theorem reading_mem_span {P : Fin (n - 1) → Prop} {x : TLCat.obj k δ n ⟶ TLCat.obj k δ n}
    (hx : x ∈ span k {z | ∃ w r, P r ∧ w ≫ turnback k δ r = z}) :
    reading δ n n x ∈ span k {z | ∃ w r, P r ∧ w ≫ diagram δ (capCup r) = z} := by
  refine span_mono ?_ (map_span (reading δ n n).toLinearMap _ ▸ mem_map_of_mem hx)
  rintro _ ⟨_, ⟨w, r, hr, rfl⟩, rfl⟩
  exact ⟨_, r, hr, by rw [← reading_turnback, ← reading_comp]; rfl⟩

end Turnbacks

variable {p : ℕ} {A : ℂˣ} {δ : ℂ} {a b c : ℕ}

/-- The Jones–Wenzl idempotents do not depend on the ring of the coefficients. -/
theorem mapCoeff_jonesWenzl {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {d : R} {t : S}
    (h : φ d = t) (hu : ∀ j < c, IsUnit ((Polynomial.Chebyshev.S R j).eval d)) :
    TL.mapCoeff φ d c h (jonesWenzl R d c) = jonesWenzl S t c := by
  refine TL.clasp_unique (eps_jonesWenzl _ _) (fun _ hD => jonesWenzl_mul_basis (fun j hj => ?_) hD)
    ((congrArg φ (eps_jonesWenzl d c)).trans (map_one φ)) fun D hD => ?_
  · rw [← h, ← Polynomial.Chebyshev.map_S φ, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    exact (hu j hj).map φ
  · rw [← TL.mapCoeff_basis φ d c h, ← map_mul, jonesWenzl_mul_basis hu hD, map_zero]

variable (hp : p.Prime) (hodd : Odd p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
include hp hodd hA hδ

/-- The value of a loop lies in `O_p`, and the coloured loops have values which are units. -/
theorem exists_loopValue : ∃ d : WRT.integralRing p A, (d : ℂ) = δ ∧
    ∀ j : ℕ, j + 1 < p → IsUnit ((Polynomial.Chebyshev.S _ j).eval d) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := fun h => by subst h; exact absurd hodd (by decide)
  have hq := KirbyColour.isPrimitiveRoot_sq_subring hA (WRT.coe_mem_integralRing hp2 hA)
  obtain ⟨v, hv⟩ := hq.isUnit hp.ne_zero
  have hvA : Units.map (WRT.integralRing p A).subtype v = A ^ 2 :=
    Units.ext (congrArg Subtype.val hv)
  refine ⟨-(v : WRT.integralRing p A) - ((v⁻¹ : (WRT.integralRing p A)ˣ) : WRT.integralRing p A),
    ?_, fun j hj => ?_⟩
  · have h := congrArg (fun u : ℂˣ => -(u : ℂ) - ((u⁻¹ : ℂˣ) : ℂ)) hvA
    exact Eq.trans h (by simp [hδ])
  · rw [WRT.eval_S_neg_qInt_two]
    exact (isUnit_one.neg.pow j).mul
      (KirbyColour.isUnit_qInt hp hp2 (hv ▸ hq) (Nat.not_dvd_of_pos_of_lt j.succ_pos hj))

/-- The values of the coloured loops are not zero. -/
theorem isUnit_chebyshevS {j : ℕ} (hj : j + 1 < p) :
    IsUnit ((Polynomial.Chebyshev.S ℂ j).eval δ) := by
  obtain ⟨d, rfl, h⟩ := exists_loopValue hp hodd hA hδ
  exact Polynomial.Chebyshev.algebraMap_eval_S (R' := ℂ) d j ▸ (h j hj).map (algebraMap _ ℂ)

/-- The Jones–Wenzl idempotent of diagrams is read as that of planar matchings, and kills the
turnbacks. -/
theorem exists_reading_eq (hc : c + 2 ≤ p) : ∃ J : TLCat.obj ℂ δ c ⟶ TLCat.obj ℂ δ c,
    J = jonesWenzl ℂ δ c ∧ reading δ c c J = (Canon.TL.jonesWenzl δ c).asHom ∧
      ∀ r, turnback ℂ δ r ≫ J = 0 := by
  have hu : ∀ j < c, IsUnit ((Polynomial.Chebyshev.S ℂ j).eval δ) := fun j hj =>
    isUnit_chebyshevS hp hodd hA hδ (by omega)
  exact ⟨_, rfl, reading_jonesWenzl hu rfl, fun r => jonesWenzl_mul_gen hu r (by omega)⟩

/-- **The Jones–Wenzl idempotent kills the turnbacks.** -/
theorem capCup_comp_jonesWenzl (hc : c + 2 ≤ p) (r : Fin (c - 1)) :
    diagram δ (capCup r) ≫ (Canon.TL.jonesWenzl δ c).asHom = 0 := by
  obtain ⟨J, -, h, h0⟩ := exists_reading_eq hp hodd hA hδ hc
  rw [← h, ← reading_turnback, ← reading_comp, h0, map_zero]

/-- **The idempotents on two neighbouring bundles kill the turnbacks inside the bundles.** -/
theorem capCup_comp_tensorHom (ha : a + 2 ≤ p) (hb : b + 2 ≤ p) (r : Fin (a + b - 1))
    (hr : (r : ℕ) + 1 ≠ a) : diagram δ (capCup r) ≫
      Canon.TL.tensorHom δ (Canon.TL.jonesWenzl δ a).asHom (Canon.TL.jonesWenzl δ b).asHom = 0 := by
  obtain ⟨x, -, hx, hx0⟩ := exists_reading_eq hp hodd hA hδ ha
  obtain ⟨y, -, hy, hy0⟩ := exists_reading_eq hp hodd hA hδ hb
  rw [← hx, ← hy, ← reading_turnback, ← reading_tensorHom, ← reading_comp,
    turnback_comp_tensorHom hx0 hy0 r hr, map_zero]

/-- **The Jones–Wenzl idempotent differs from the straight strands by turnbacks.** -/
theorem jonesWenzl_sub_id_mem (hc : c + 2 ≤ p) : (Canon.TL.jonesWenzl δ c).asHom - 𝟙 _ ∈
    span ℂ {x | ∃ y, ∃ r : Fin (c - 1), y ≫ diagram δ (capCup r) = x} := by
  obtain ⟨J, hJ, h, -⟩ := exists_reading_eq hp hodd hA hδ hc
  rw [← h, ← reading_id, ← map_sub]
  simpa only [true_and] using reading_mem_span (P := fun _ => True)
    (by simpa only [true_and] using sub_id_mem_span hJ)

/-- **The idempotents on two neighbouring bundles differ from the straight strands by turnbacks
inside the bundles.** -/
theorem tensorHom_sub_id_mem (ha : a + 2 ≤ p) (hb : b + 2 ≤ p) :
    Canon.TL.tensorHom δ (Canon.TL.jonesWenzl δ a).asHom (Canon.TL.jonesWenzl δ b).asHom - 𝟙 _ ∈
      span ℂ {x | ∃ y, ∃ r : Fin (a + b - 1),
        (r : ℕ) + 1 ≠ a ∧ y ≫ diagram δ (capCup r) = x} := by
  obtain ⟨x, hx, hx', -⟩ := exists_reading_eq hp hodd hA hδ ha
  obtain ⟨y, hy, hy', -⟩ := exists_reading_eq hp hodd hA hδ hb
  rw [← hx', ← hy', ← reading_tensorHom, ← reading_id, ← map_sub]
  exact reading_mem_span (tensorHom_sub_id_mem_span (sub_id_mem_span hx) (sub_id_mem_span hy))

/-- **The Jones–Wenzl idempotent absorbs the morphisms of its strands**, up to a number. -/
theorem exists_comp_jonesWenzl_eq (hc : c + 2 ≤ p)
    (x : Canon.TLCat.of δ c ⟶ Canon.TLCat.of δ c) : ∃ r : ℂ,
      x ≫ (Canon.TL.jonesWenzl δ c).asHom = r • (Canon.TL.jonesWenzl δ c).asHom ∧
        (Canon.TL.jonesWenzl δ c).asHom ≫ x = r • (Canon.TL.jonesWenzl δ c).asHom := by
  have hu : ∀ j < c, IsUnit ((Polynomial.Chebyshev.S ℂ j).eval δ) := fun j hj =>
    isUnit_chebyshevS hp hodd hA hδ (by omega)
  obtain ⟨J, hJ, h, -⟩ := exists_reading_eq hp hodd hA hδ hc
  obtain ⟨y, rfl⟩ := (reading δ c c).surjective x
  refine ⟨TL.eps ℂ δ c y, ?_, ?_⟩ <;> rw [← h, ← reading_comp, ← map_smul, hJ]
  · exact congrArg _ (jonesWenzl_mul hu y)
  · exact congrArg _ (mul_jonesWenzl hu y)

/-- **The Jones–Wenzl idempotent has coefficients in `O_p`.** -/
theorem jonesWenzl_mem_integralHoms (hc : c + 2 ≤ p) :
    (Canon.TL.jonesWenzl δ c).asHom ∈ Canon.TL.integralHoms (WRT.integralRing p A) δ c c := by
  obtain ⟨J, hJ, h, -⟩ := exists_reading_eq hp hodd hA hδ hc
  obtain ⟨d, hd, hu⟩ := exists_loopValue hp hodd hA hδ
  rw [← h, reading_eq_sum hJ, ← mapCoeff_jonesWenzl (WRT.integralRing p A).subtype hd
    fun j hj => hu j (by omega)]
  exact sum_mem fun D _ => Canon.TL.smul_mem_integralHoms (SetLike.coe_mem _)
    (Canon.TL.diagram_mem_integralHoms _)

end FurtherTheorems.GraphLikeBasis
