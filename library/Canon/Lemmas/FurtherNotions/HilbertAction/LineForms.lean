/-
The products with the powers of the line bundle on the nested Hilbert schemes of the plane.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.LineFrames
import Canon.Lemmas.FurtherNotions.HilbertAction.TautologicalForms

/-!
# The line bundle on the nested Hilbert schemes

The product of a coherent sheaf with the dual of the line bundle is coherent, and every coherent
sheaf is such a product.

## Main results

* `Supplements.HilbertKTheory.IsCoherent.lineForms`: the product is coherent.
* `Supplements.HilbertKTheory.exists_lineForms_iso`: every coherent sheaf is one.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site

variable {s : Finset ℕ} {d : ℕ} {G : Site s ⥤ ModuleCat.{0} ℂ} {A A' : Site s}

/-- The coefficient of a generator as a morphism. -/
def LineFrame.vectorHom (L : LineFrame d A.chart) (c : L.large.1) :
    A.up (degree c) ⟶ A.up L.weight :=
  Hom.mk (subset_refl A.chart) (L.vector c) <| by
    rw [add_sub_add_left_eq_sub]
    exact L.vector_mem c

/-- The value of a form at a generator of the line bundle. -/
def LineFrame.eval (L : LineFrame d A.chart) (G : Site s ⥤ ModuleCat.{0} ℂ) :
    (forms (d + 1) G).obj A →ₗ[ℂ] G.obj (A.up L.weight) :=
  ∑ c : L.large.1, (G.map (L.vectorHom c)).hom ∘ₗ LinearMap.proj c.1 ∘ₗ Submodule.subtype _

theorem LineFrame.eval_apply (L : LineFrame d A.chart) (ω : (forms (d + 1) G).obj A) :
    L.eval G ω = ∑ c : L.large.1, G.map (L.vectorHom c) (ω.1 c) := by
  rw [eval, LinearMap.sum_apply]
  rfl

namespace LineFrame

variable (L : LineFrame d A.chart)

/-- The value of the form at a monomial as a morphism. -/
def valueHom (m : ℕ × ℕ) : A.up L.weight ⟶ A.up (degree m) :=
  Hom.mk (subset_refl A.chart) (L.value m) <| by
    rw [add_sub_add_left_eq_sub]
    exact L.value_mem m

variable (hG : IsLinear G)

include hG

/-- The forms that vanish at the generator are those that vanish on the larger ideal. -/
theorem eval_eq_zero {ω : (forms (d + 1) G).obj A} :
    L.eval G ω = 0 ↔ ω.1 ∈ formSubmodule d G A := by
  have hω := (mem_formSubmodule_iff hG L.large L.card_large).1 ω.2
  rw [mem_formSubmodule_iff hG L.small L.card_small, L.eval_apply]
  refine ⟨fun h m => ?_, fun h => ?_⟩
  · have h1 (c : L.large.1) : G.map (coeffHom A L.large m c) (ω.1 c) =
        G.map (L.valueHom m) (G.map (L.vectorHom c) (ω.1 c)) +
          ∑ b : L.small.1,
            G.map (coeffHom A L.small m b) (G.map (coeffHom A L.large b c) (ω.1 c)) := by
      simp only [map_map]
      refine (hG.map_sum (t := Finset.univ) (f := fun i : Option L.small.1 =>
        i.elim (L.vectorHom c ≫ L.valueHom m) fun b =>
          coeffHom A L.large b c ≫ coeffHom A L.small m b)
        ?_ _).trans (Fintype.sum_option _)
      rw [Fintype.sum_option]
      show coeff L.large m c = res _ (L.vector c) * L.value m +
        ∑ b : L.small.1, res _ (coeff L.large b c) * coeff L.small m b
      simp only [res_self]
      rw [mul_comm, L.value_mul_vector, sub_add_eq_add_sub, eq_sub_iff_add_eq]
      exact congrArg _ (Finset.sum_congr rfl fun b _ => mul_comm _ _)
    rw [hω m, Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_add_distrib, ← map_sum, h, map_zero,
      zero_add, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [← map_sum, ← hω b]
  · have h1 (b : L.small.1) : ∑ c : L.large.1,
        G.map (L.vectorHom c) (G.map (coeffHom A L.small c b) (ω.1 b)) = 0 := by
      simp only [map_map]
      refine (hG.map_sum (h := Hom.mk (A := A.up (degree b)) (B := A.up L.weight)
        (subset_refl A.chart) 0 (zero_mem _)) ?_ _).symm.trans (hG.map_zero rfl _)
      show 0 = ∑ c : L.large.1, res _ (coeff L.small c b) * L.vector c
      simp only [res_self]
      rw [← L.sum_vector_mul_coeff L.card_small b]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [Finset.sum_congr rfl fun (c : L.large.1) _ => congrArg _ (h c)]
    simp only [map_sum]
    rw [Finset.sum_comm, Finset.sum_eq_zero fun b _ => h1 b]

/-- The value at the generator is arbitrary. -/
theorem eval_surjective : Function.Surjective (L.eval G) := fun y => by
  obtain ⟨ω, hω, h⟩ := exists_form hG L.large L.card_large fun c => G.map (L.valueHom c) y
  refine ⟨⟨ω, hω⟩, (L.eval_apply _).trans ?_⟩
  simp only [h, map_map]
  refine (hG.map_sum (h := 𝟙 _) ?_ _).symm.trans (by rw [G.map_id]; rfl)
  show 1 = ∑ c : L.large.1, res _ (L.value c) * L.vector c
  simp only [res_self]
  rw [← L.ratio_self]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- The values at two generators. -/
theorem eval_map (L' : LineFrame d A'.chart) (f : A ⟶ A') (g : A.up L.weight ⟶ A'.up L'.weight)
    (hg : Hom.fn g = Hom.fn f * (L.map (Hom.le f)).ratio L') (ω : (forms (d + 1) G).obj A) :
    L'.eval G ((forms (d + 1) G).map f ω) = G.map g (L.eval G ω) := by
  have hω := (mem_formSubmodule_iff hG L.large L.card_large).1 ω.2
  have h1 (c' : L'.large.1) : ((forms (d + 1) G).map f ω).1 c' =
      ∑ c : L.large.1, G.map (Hom.up f (degree c')) (G.map (coeffHom A L.large c' c) (ω.1 c)) :=
    (congrArg (G.map (Hom.up f (degree c'))) (hω c')).trans (map_sum _ _ _)
  rw [L'.eval_apply, L.eval_apply, map_sum, Finset.sum_congr rfl fun c' _ => congrArg _ (h1 c')]
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [map_map]
  refine (hG.map_sum ?_ _).symm
  have h2 := (L.map (Hom.le f)).ratio_mul_vector L' c
  show res (Hom.le f) (L.vector c) * Hom.fn g = ∑ c' : L'.large.1,
    res (subset_refl A'.chart) (res (Hom.le f) (coeff L.large c' c) * Hom.fn f) * L'.vector c'
  simp only [res_self, res_coeff]
  calc res (Hom.le f) (L.vector c) * Hom.fn g
      = Hom.fn f * ((L.map (Hom.le f)).ratio L' * (L.map (Hom.le f)).vector c) := by
        rw [hg, mul_comm, mul_assoc]
        rfl
    _ = _ := by
        rw [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [mul_comm (coeff _ _ _), mul_assoc, mul_comm (coeff _ _ _)]
        rfl

/-- The sections of the product with the dual of the line bundle. -/
def equiv : (lineForms d G).obj A ≃ₗ[ℂ] G.obj (A.up L.weight) :=
  (Submodule.quotEquivOfEq _ _ (Submodule.ext fun _ => (L.eval_eq_zero hG).symm)).trans
    ((L.eval G).quotKerEquivOfSurjective (L.eval_surjective hG))

theorem equiv_map (L' : LineFrame d A'.chart) (f : A ⟶ A') (g : A.up L.weight ⟶ A'.up L'.weight)
    (hg : Hom.fn g = Hom.fn f * (L.map (Hom.le f)).ratio L') (ω : (lineForms d G).obj A) :
    L'.equiv hG ((lineForms d G).map f ω) = G.map g (L.equiv hG ω) := by
  obtain ⟨ω, rfl⟩ := Submodule.Quotient.mk_surjective _ ω
  exact L.eval_map hG L' f g hg ω

end LineFrame

/-- Over a chart the product with the dual of the line bundle is a twist. -/
def isoOverLineForms {M : Finset (Finset (ℕ × ℕ))} (L : LineFrame d M) (hG : IsLinear G) :
    IsoOver M (lineForms d G) (shift L.weight ⋙ G) where
  app A hA := (L.map hA).equiv hG
  naturality f hA hB ω := (L.map hA).equiv_map hG (L.map hB) f (Hom.up f L.weight)
    (by rw [L.map_map, LineFrame.ratio_self, mul_one]; rfl) ω

theorem nonempty_lineFrame {M : Finset (Finset (ℕ × ℕ))} (hM : M.image Finset.card = s)
    (hs : d ∈ s) (hs' : d + 1 ∈ s) : Nonempty (LineFrame d M) := by
  obtain ⟨B, hB, hB'⟩ := Finset.mem_image.1 (hM.symm ▸ hs)
  obtain ⟨C, hC, hC'⟩ := Finset.mem_image.1 (hM.symm ▸ hs')
  exact ⟨(exists_lineFrame (B := ⟨B, hB⟩) (C := ⟨C, hC⟩) hB' hC').choose⟩

/-- The product of a coherent sheaf with the dual of the line bundle is coherent. -/
protected theorem IsCoherent.lineForms (hG : IsCoherent G) (hs : d ∈ s) (hs' : d + 1 ∈ s) :
    IsCoherent (lineForms d G) :=
  isCoherent_of_isoOver fun A => by
    obtain ⟨L⟩ := nonempty_lineFrame A.image_card hs hs'
    exact ⟨_, hG.shift L.weight, ⟨isoOverLineForms L hG.isLinear⟩⟩

theorem IsCoherent.iterate_lineForms (hG : IsCoherent G) (hs : d ∈ s) (hs' : d + 1 ∈ s) (k : ℕ) :
    IsCoherent ((lineForms d)^[k] G) :=
  Function.Iterate.rec IsCoherent hG (fun _ hG => hG.lineForms hs hs') k

section

variable (L : ∀ M : {M : Finset (Finset (ℕ × ℕ)) // M.image Finset.card = s}, LineFrame d M.1)

/-- The product with the line bundle, given by generators on the charts, on the open sets. -/
def lineShift : Site s ⥤ Site s where
  obj A := A.up (-(L A.1).weight)
  map {A A'} f := Hom.mk (A := A.up (-(L A.1).weight)) (B := A'.up (-(L A'.1).weight))
    (Hom.le (A := A) (B := A') f) (Hom.fn f * (L A'.1).ratio ((L A.1).map (Hom.le f))) <| by
      have h := mul_mem_piece (Hom.mem f) ((L A'.1).ratio_mem ((L A.1).map (Hom.le f)))
      convert h using 2
      show A'.weight + -(L A'.1).weight - (A.weight + -(L A.1).weight) =
        A'.weight - A.weight + ((L A.1).weight - (L A'.1).weight)
      abel
  map_id A := hom_ext <| by
    show 1 * (L A.1).ratio ((L A.1).map (subset_refl _)) = 1
    rw [LineFrame.map_self, LineFrame.ratio_self, one_mul]
  map_comp {A A' A''} f g := hom_ext <| by
    show res (Hom.le g) (Hom.fn f) * Hom.fn g * (L A''.1).ratio ((L A.1).map _) =
      res (Hom.le g) (Hom.fn f * (L A'.1).ratio ((L A.1).map (Hom.le f))) *
        (Hom.fn g * (L A''.1).ratio ((L A'.1).map (Hom.le g)))
    rw [map_mul, LineFrame.res_ratio, LineFrame.map_map,
      ← (L A''.1).ratio_mul_ratio ((L A'.1).map (Hom.le g))]
    ring

/-- The products with two generators differ by a unit. -/
def LineFrame.upIso (L L' : LineFrame d A.chart) : A.up (-L'.weight) ≅ A.up (-L.weight) where
  hom := Hom.mk (A := A.up (-L'.weight)) (B := A.up (-L.weight)) (subset_refl A.chart) (L.ratio L')
    (by convert L.ratio_mem L' using 2; show A.weight + _ - (A.weight + _) = _; abel)
  inv := Hom.mk (A := A.up (-L.weight)) (B := A.up (-L'.weight)) (subset_refl A.chart) (L'.ratio L)
    (by convert L'.ratio_mem L using 2; show A.weight + _ - (A.weight + _) = _; abel)
  hom_inv_id := hom_ext <| by
    show res _ (L.ratio L') * L'.ratio L = 1
    rw [res_self, L.ratio_mul_ratio, L.ratio_self]
  inv_hom_id := hom_ext <| by
    show res _ (L'.ratio L) * L.ratio L' = 1
    rw [res_self, L'.ratio_mul_ratio, L'.ratio_self]

/-- Over a chart the product with the line bundle is a twist. -/
def isoOverLineShift (G : Site s ⥤ ModuleCat.{0} ℂ) (A : Site s) :
    IsoOver A.chart (lineShift L ⋙ G) (shift (-(L A.1).weight) ⋙ G) where
  app A' hA := (G.mapIso (((L A.1).map hA).upIso (L A'.1))).toLinearEquiv
  naturality {A' A''} f hA hB x := by
    refine (map_map ((lineShift L).map f) (((L A.1).map hB).upIso (L A''.1)).hom x).trans
      (Eq.trans ?_ (map_map (((L A.1).map hA).upIso (L A'.1)).hom
        (Hom.up f (-(L A.1).weight)) x).symm)
    refine map_congr ?_ _
    show res (subset_refl A''.chart) (Hom.fn f * (L A''.1).ratio ((L A'.1).map (Hom.le f))) *
        ((L A.1).map hB).ratio (L A''.1) =
      res (Hom.le f) (((L A.1).map hA).ratio (L A'.1)) * Hom.fn f
    rw [res_self, LineFrame.res_ratio, LineFrame.map_map, mul_assoc, mul_comm (LineFrame.ratio _ _),
      LineFrame.ratio_mul_ratio, mul_comm]

protected theorem IsCoherent.lineShift (hG : IsCoherent G) : IsCoherent (lineShift L ⋙ G) :=
  isCoherent_of_isoOver fun A => ⟨_, hG.shift _, ⟨isoOverLineShift L G A⟩⟩

end

/-- Every coherent sheaf is a product with the dual of the line bundle. -/
theorem exists_lineForms_iso (hG : IsCoherent G) (hs : d ∈ s) (hs' : d + 1 ∈ s) :
    ∃ F, IsCoherent F ∧ ∀ F', (F' ≅ F) → Nonempty (lineForms d F' ≅ G) := by
  obtain ⟨L⟩ : Nonempty (∀ M : {M : Finset (Finset (ℕ × ℕ)) // M.image Finset.card = s},
      LineFrame d M.1) := ⟨fun M => (nonempty_lineFrame M.2 hs hs').some⟩
  refine ⟨_, IsCoherent.lineShift L hG, fun F' i => ?_⟩
  have hF := ((IsCoherent.lineShift L hG).of_iso i.symm).isLinear
  let κ (A : Site s) : (lineShift L).obj (A.up (L A.1).weight) ≅ A :=
    { hom := restrict (subset_refl A.chart) (add_neg_cancel_right _ _)
      inv := restrict (subset_refl A.chart) (add_neg_cancel_right _ _).symm
      hom_inv_id := hom_ext ((mul_one _).trans (map_one _))
      inv_hom_id := hom_ext ((mul_one _).trans (map_one _)) }
  refine ⟨NatIso.ofComponents (fun A => ((((L A.1).equiv hF).trans
    (i.app (A.up (L A.1).weight)).toLinearEquiv).trans (G.mapIso (κ A)).toLinearEquiv).toModuleIso)
    fun {A A'} f => ModuleCat.hom_ext <| LinearMap.ext fun ω => ?_⟩
  have hg : Hom.fn f * ((L A.1).map (Hom.le f)).ratio (L A'.1) ∈
      piece A'.chart ((A'.up (L A'.1).weight).weight - (A.up (L A.1).weight).weight) := by
    have h := mul_mem_piece (Hom.mem f) (((L A.1).map (Hom.le f)).ratio_mem (L A'.1))
    convert h using 2
    show A'.weight + _ - (A.weight + _) = A'.weight - A.weight + (_ - (L A.1).weight)
    abel
  let g : A.up (L A.1).weight ⟶ A'.up (L A'.1).weight :=
    Hom.mk (A := A.up (L A.1).weight) (B := A'.up (L A'.1).weight)
      (Hom.le (A := A) (B := A') f) _ hg
  refine (congrArg (fun x => G.map (κ A').hom (i.hom.app _ x))
    ((L A.1).equiv_map hF (L A'.1) f g rfl ω)).trans ?_
  refine (congrArg (G.map (κ A').hom) (app_map (f := i.hom) g _)).trans ?_
  refine (map_map ((lineShift L).map g) (κ A').hom _).trans
    (Eq.trans (map_congr ?_ _) (map_map (κ A).hom f _).symm)
  show res (subset_refl A'.chart) (Hom.fn f * ((L A.1).map (Hom.le f)).ratio (L A'.1) *
    (L A'.1).ratio ((L A.1).map (Hom.le f))) * 1 = res (Hom.le f) 1 * Hom.fn f
  rw [mul_one, res_self, mul_assoc, LineFrame.ratio_mul_ratio, LineFrame.ratio_self, mul_one,
    map_one, one_mul]

/-- There is a coherent sheaf with a given product with a power of the dual of the line bundle. -/
theorem exists_iterate_lineForms_iso (hG : IsCoherent G) (hs : d ∈ s) (hs' : d + 1 ∈ s) (n : ℕ) :
    ∃ F, IsCoherent F ∧ Nonempty ((lineForms d)^[n] F ≅ G) := by
  induction n generalizing G with
  | zero => exact ⟨G, hG, ⟨Iso.refl G⟩⟩
  | succ n ih =>
    obtain ⟨F, hF, h⟩ := exists_lineForms_iso hG hs hs'
    obtain ⟨F', hF', ⟨i⟩⟩ := ih hF
    rw [Function.iterate_succ']
    exact ⟨F', hF', h _ i⟩

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {q t : K}
  {e : (Site s ⥤ ModuleCat.{0} ℂ) → V} {M : Finset (Finset (ℕ × ℕ))}

/-- A twist multiplies the values of an additive function with a character. -/
theorem IsAdditive.eq_shift (he : IsAdditive q t e) (hG : IsCoherent G) (w : ℤ × ℤ) :
    e (shift w ⋙ G) = (q ^ w.1 * t ^ w.2) • e G :=
  he.eq_smul hG (hG.shift w) w (Iso.refl _)

/-- The value at the product with the dual of the tautological bundle of an additive function that
depends only on the sheaves over a chart. -/
theorem IsAdditive.eq_forms (he : IsAdditive q t e)
    (hM : ∀ F G, IsCoherent F → IsCoherent G → IsoOver M F G → e F = e G) (hG : IsCoherent G)
    {n : ℕ} (hn : n ∈ s) (B : M) (hB : B.1.card = n) :
    e (forms n G) = (∑ b : B.1, q ^ (degree b).1 * t ^ (degree b).2) • e G := by
  have h (b : B.1) := hG.shift (degree b)
  rw [hM _ _ (hG.forms hn) (isCoherent_piSheaf h) (isoOverForms hG.isLinear B hB),
    (he.isCoherent_piSheaf_and h).2, Finset.sum_smul]
  exact Finset.sum_congr rfl fun b _ => he.eq_shift hG _

/-- The values at the products with tensor powers of the dual of the tautological bundle. -/
theorem IsAdditive.eq_iterate_forms (he : IsAdditive q t e)
    (hM : ∀ F G, IsCoherent F → IsCoherent G → IsoOver M F G → e F = e G) (hG : IsCoherent G)
    (hd : d ∈ s) (B : M) (hB : B.1.card = d) (k : ℕ) :
    e ((forms d)^[k] G) = (∑ b : B.1, q ^ (degree b).1 * t ^ (degree b).2) ^ k • e G := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', he.eq_forms hM (hG.iterate_forms hd k) hd B hB, ih, smul_smul,
      pow_succ']

/-- The value at the product with the dual of the line bundle of an additive function that depends
only on the sheaves over a chart. -/
theorem IsAdditive.eq_lineForms (he : IsAdditive q t e)
    (hM : ∀ F G, IsCoherent F → IsCoherent G → IsoOver M F G → e F = e G) (hG : IsCoherent G)
    (hs : d ∈ s) (hs' : d + 1 ∈ s) (L : LineFrame d M) :
    e (lineForms d G) = (q ^ L.weight.1 * t ^ L.weight.2) • e G := by
  rw [hM _ _ (hG.lineForms hs hs') (hG.shift _) (isoOverLineForms L hG.isLinear), he.eq_shift hG]

/-- The values at the products with powers of the dual of the line bundle. -/
theorem IsAdditive.eq_iterate_lineForms (he : IsAdditive q t e)
    (hM : ∀ F G, IsCoherent F → IsCoherent G → IsoOver M F G → e F = e G) (hG : IsCoherent G)
    (hs : d ∈ s) (hs' : d + 1 ∈ s) (L : LineFrame d M) (k : ℕ) :
    e ((lineForms d)^[k] G) = (q ^ L.weight.1 * t ^ L.weight.2) ^ k • e G := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', he.eq_lineForms hM (hG.iterate_lineForms hs hs' k) hs hs' L,
      ih, smul_smul, pow_succ']

end

end Supplements.HilbertKTheory

end
