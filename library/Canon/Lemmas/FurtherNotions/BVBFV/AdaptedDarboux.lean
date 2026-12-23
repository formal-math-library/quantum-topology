/-
Darboux bases from the bases adapted to a fibre.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Bases
import Canon.Lemmas.FurtherNotions.BVBFV.Laplacian

/-!
# Darboux bases adapted to a fibre

The data of a fibre BV integral contain a basis `e` of the Lagrangian and a dual family `f`, whose
members need not pair to zero among themselves.  Subtracting half of their pairings times the `e`
they do, and then with a Darboux basis of the base they make a Darboux basis of the whole space.

## Main results

* `FurtherNotions.FibreStokes.isDarbouxBasis_adapted`
-/

open Module BVBFV FurtherNotions.OddSymplectic

noncomputable section

namespace FurtherNotions.FibreStokes

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)} {m : ℕ} {u : GradedBasis V₀}
  {e f : Fin m → Σ g, V g} {v : GradedBasis V}

/-- The dual family, made isotropic: half of its pairings times the `e` are subtracted. -/
def isotropic (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (e f : Fin m → Σ g, V g) (r : Fin m) :
    V (f r).1 :=
  (f r).2 - (2⁻¹ : ℝ) • ∑ s, b (f r).1 (f s).1 (f r).2 (f s).2 •
    componentMap (f r).1 (e s).1 (e s).2

/-- The pairings of the isotropic family. -/
theorem pairing_isotropic (hb : IsOddSymplectic b) (had : IsAdapted b Φ L u e f v) (r : Fin m)
    {k : ℤ} (y : V k) : b (f r).1 k (isotropic b e f r) y = b (f r).1 k (f r).2 y -
      2⁻¹ * ∑ s, b (f r).1 (f s).1 (f r).2 (f s).2 * b (e s).1 k (e s).2 y := by
  simp only [isotropic, map_sub, map_smul, map_sum, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun s _ => ?_))
  by_cases h : b (f r).1 (f s).1 (f r).2 (f s).2 = 0
  · rw [h, zero_mul, zero_mul]
  rw [IsAdapted.pairing_componentMap]
  by_contra hne
  have := had.degree_dual hb.2.2.1 s
  exact h (by rw [hb.2.2.1 _ _ (by omega), LinearMap.zero_apply, LinearMap.zero_apply])

variable {κ : Type*} {d d' : κ → ℤ} {x : ∀ i, V₀ (d i)} {ξ : ∀ i, V₀ (d' i)}

/-- The images of vectors of the base, and the `e`. -/
def positions (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (x : ∀ i, V₀ (d i)) (e : Fin m → Σ g, V g) :
    ∀ k : κ ⊕ Fin m, V (Sum.elim d (fun r => (e r).1) k)
  | Sum.inl i => Φ (d i) (x i)
  | Sum.inr r => (e r).2

/-- The images of vectors of the base, and the isotropic family. -/
def momenta (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (ξ : ∀ i, V₀ (d' i))
    (e f : Fin m → Σ g, V g) : ∀ k : κ ⊕ Fin m, V (Sum.elim d' (fun r => (f r).1) k)
  | Sum.inl i => Φ (d' i) (ξ i)
  | Sum.inr r => isotropic b e f r

/-- **A Darboux basis adapted to a fibre.** -/
theorem isDarbouxBasis_adapted [DecidableEq κ] (hb : IsOddSymplectic b)
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k)))
    (had : IsAdapted b Φ L u e f v) (hx : IsDarbouxBasis b₀ x ξ fun _ => 1) :
    IsDarbouxBasis b (positions Φ x e) (momenta b Φ ξ e f) fun _ => 1 := by
  have hiso : ∀ r s, b (e r).1 (e s).1 (e r).2 (e s).2 = 0 := fun r s =>
    mem_orthogonal_iff.1 ((hL _).2.symm.le (had.mem r)).1 _ _ (had.mem s)
  have heΦ : ∀ r k y, b (e r).1 k (e r).2 (Φ k y) = 0 := fun r k y =>
    mem_orthogonal_iff.1 ((hL _).1 (had.mem r)) k _ ⟨y, rfl⟩
  have hfΦ : ∀ r k y, b (f r).1 k (f r).2 (Φ k y) = 0 := fun r k y =>
    mem_orthogonal_iff.1 (had.orth r) k _ ⟨y, rfl⟩
  have hfe : ∀ r s, b (f r).1 (e s).1 (f r).2 (e s).2 = if s = r then 1 else 0 := fun r s =>
    (hb.2.2.2.1 _ _ _ _).trans (had.dual s r)
  have hff : ∀ r s, b (f r).1 (f s).1 (isotropic b e f r) (isotropic b e f s) = 0 := fun r s => by
    rw [pairing_isotropic hb had, hb.2.2.2.1, pairing_isotropic hb had]
    have h : ∀ t, b (e t).1 (f s).1 (e t).2 (isotropic b e f s) = if t = s then 1 else 0 :=
      fun t => by
        rw [hb.2.2.2.1, pairing_isotropic hb had, hfe]
        simp [hiso]
    have h' : ∀ t, b (e t).1 (f r).1 (e t).2 (f r).2 = if t = r then 1 else 0 := fun t =>
      had.dual t r
    simp only [h, h', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hb.2.2.2.1 (f s).1]
    ring
  refine ⟨?_, fun _ => Or.inl rfl, ?_, ?_, ?_, fun g => ?_⟩
  · rintro (i | r)
    · exact hx.degree i
    · show (e r).1 + (f r).1 = -1
      have := had.degree_dual hb.2.2.1 r
      omega
  · rintro (i | r) (j | s)
    · exact (hΦ _ _ _ _).trans ((hx.pairing i j).trans (if_congr (by simp) rfl rfl))
    · show b (d i) (f s).1 (Φ _ (x i)) (isotropic b e f s) = 0
      rw [hb.2.2.2.1, pairing_isotropic hb had]
      simp [heΦ, hfΦ]
    · exact heΦ r _ _
    · show b (e r).1 (f s).1 (e r).2 (isotropic b e f s) = _
      rw [hb.2.2.2.1, pairing_isotropic hb had, hfe]
      simp [hiso]
  · rintro (i | r) (j | s)
    · exact (hΦ _ _ _ _).trans (hx.pairing_left i j)
    · exact (hb.2.2.2.1 _ _ _ _).trans (heΦ s _ _)
    · exact heΦ r _ _
    · exact hiso r s
  · rintro (i | r) (j | s)
    · exact (hΦ _ _ _ _).trans (hx.pairing_right i j)
    · show b (d' i) (f s).1 (Φ _ (ξ i)) (isotropic b e f s) = 0
      rw [hb.2.2.2.1, pairing_isotropic hb had]
      simp [heΦ, hfΦ]
    · show b (f r).1 (d' j) (isotropic b e f r) (Φ _ (ξ j)) = 0
      rw [pairing_isotropic hb had]
      simp [heΦ, hfΦ]
    · exact hff r s
  · set S : Submodule ℝ (V g) := Submodule.span ℝ {w : V g | ∃ i,
      (⟨g, w⟩ : Σ g, V g) = ⟨Sum.elim d (fun r => (e r).1) i, positions Φ x e i⟩ ∨
        (⟨g, w⟩ : Σ g, V g) = ⟨Sum.elim d' (fun r => (f r).1) i, momenta b Φ ξ e f i⟩}
    have hbase : ∀ y : V₀ g, Φ g y ∈ S := fun y => by
      have hy := (hx.span g).ge (Submodule.mem_top (x := y))
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi | hi⟩ := hy
        · exact Submodule.subset_span ⟨Sum.inl i, Or.inl
            (congrArg (fun p : Σ g, V₀ g => (⟨p.1, Φ p.1 p.2⟩ : Σ g, V g)) hi)⟩
        · exact Submodule.subset_span ⟨Sum.inl i, Or.inr
            (congrArg (fun p : Σ g, V₀ g => (⟨p.1, Φ p.1 p.2⟩ : Σ g, V g)) hi)⟩
      | zero => rw [map_zero]; exact S.zero_mem
      | add y z _ _ hy hz => rw [map_add]; exact S.add_mem hy hz
      | smul c y _ hy => rw [map_smul]; exact S.smul_mem c hy
    have he : ∀ s, componentMap g (e s).1 (e s).2 ∈ S := fun s => by
      by_cases hs : (e s).1 = g
      · exact Submodule.subset_span ⟨Sum.inr s, Or.inl (by
          show _ = (⟨(e s).1, (e s).2⟩ : Σ g, V g)
          subst hs
          rw [componentMap_self]
          rfl)⟩
      · rw [componentMap, dif_neg hs]
        exact S.zero_mem
    refine top_le_iff.1 ((v g).span_eq.ge.trans (Submodule.span_le.2 fun w hw => ?_))
    rcases (had.range_iff g w).1 hw with ⟨i, rfl⟩ | ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hbase _
    · exact Submodule.subset_span ⟨Sum.inr r, Or.inl hr.symm⟩
    · have hg : (f r).1 = g := congrArg Sigma.fst hr
      subst hg
      have hw : w = isotropic b e f r + (2⁻¹ : ℝ) • ∑ s, b (f r).1 (f s).1 (f r).2 (f s).2 •
          componentMap (f r).1 (e s).1 (e s).2 := by
        rw [isotropic, sub_add_cancel]
        exact (sigma_mk_injective (β := V) (show (⟨(f r).1, (f r).2⟩ : Σ g, V g) = _ from hr)).symm
      rw [hw]
      exact S.add_mem (Submodule.subset_span ⟨Sum.inr r, Or.inr rfl⟩)
        (S.smul_mem _ (Submodule.sum_mem _ fun s _ => S.smul_mem _ (he s)))

end FurtherNotions.FibreStokes
