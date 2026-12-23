import Canon.Lemmas.LinearAlgebra.TriangularSpectrum
import Canon.Lemmas.GarsideBaxter.QChar.JointSpectrum
import Canon.Lemmas.GarsideBaxter.QChar.TensorDecomposition

/-!
# The spectrum of a triangular family on a tensor product

Let commuting families on `V` and `W` have decompositions into finite-dimensional spaces of
generalised eigenvectors.  A commuting family on `V ⊗ W` that differs from the Cauchy products of
the two by maps that raise the degree of the first factor has, on the sum of finitely many of the
tensor products, the spectrum of the Cauchy products.

## Main statements

* `GarsideBaxter.QChar.finrank_inf_iInf_maxGenEigenspace_of_triangular_tensor`.
-/

open Module Module.End TensorProduct

namespace GarsideBaxter.QChar

variable {K V W J ι κ Q : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] {a : J × ℕ → End K V} {b : J × ℕ → End K W} {A : ι → Submodule K V}
  {B : κ → Submodule K W} {r : ι → J × ℕ → K} {r' : κ → J × ℕ → K}

section Subspaces

variable {M α : Type*} [AddCommGroup M] [Module K M] {G : α → Submodule K M} {U : Submodule K M}

/-- An independent family of subspaces of `U` is independent in `U`. -/
theorem iSupIndep_comap_subtype (hG : iSupIndep G) (hle : ∀ i, G i ≤ U) :
    iSupIndep fun i => (G i).comap U.subtype := fun i => by
  refine disjoint_iff.2 (Submodule.map_injective_of_injective U.injective_subtype ?_)
  rw [Submodule.map_inf _ U.injective_subtype, Submodule.map_bot]
  simp only [Submodule.map_iSup, Submodule.map_comap_subtype, inf_eq_right.2 (hle _)]
  exact (hG i).eq_bot

/-- A family spanning `U` spans it from within. -/
theorem iSup_comap_subtype_eq_top (h : ⨆ i, G i = U) : ⨆ i, (G i).comap U.subtype = ⊤ := by
  refine Submodule.map_injective_of_injective U.injective_subtype ?_
  simp only [Submodule.map_iSup, Submodule.map_comap_subtype, Submodule.map_top,
    Submodule.range_subtype]
  rw [← h]
  exact iSup_congr fun i => inf_eq_right.2 (le_iSup G i)

/-- The dimension of a finite sum of independent finite-dimensional subspaces. -/
theorem finrank_iSup_finset (hG : iSupIndep G) (s : Finset α)
    (hfin : ∀ i ∈ s, FiniteDimensional K (G i)) :
    finrank K ↥(⨆ i : s, G i.1) = ∑ i ∈ s, finrank K (G i) := by
  have : ∀ i : s, FiniteDimensional K (G i.1) := fun i => hfin i.1 i.2
  have hind : iSupIndep fun i : s => (G i.1).comap (⨆ i : s, G i.1).subtype :=
    iSupIndep_comap_subtype (G := fun i : s => G i.1) (hG.comp Subtype.val_injective)
      fun i => le_iSup (fun i : s => G i.1) i
  have htop : (Finset.univ : Finset s).sup (fun i => (G i.1).comap (⨆ i : s, G i.1).subtype) = ⊤ :=
    (Finset.sup_univ_eq_iSup _).trans (iSup_comap_subtype_eq_top rfl)
  rw [← finrank_top, ← htop, finrank_sup_of_iSupIndep hind, ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  exact LinearEquiv.finrank_eq
    (LinearEquiv.ofEq _ _ (inf_eq_right.2 (le_iSup (fun i : s => G i.1) i)))

/-- Vectors of a sum of subspaces that a map sends into one member of an independent family come
from the subspaces sent to that member. -/
theorem mem_biSup_of_apply_mem {N β : Type*} [AddCommGroup N] [Module K N] {P : Set α}
    {E : α → Submodule K M} {L : β → Submodule K N} (hL : iSupIndep L) {f : M →ₗ[K] N}
    (hf : Function.Injective f) (c : α → β)
    (hle : ∀ p ∈ P, E p ≤ (L (c p)).comap f) (t : β) {z : M} (hz : z ∈ ⨆ p ∈ P, E p)
    (hzt : f z ∈ L t) : z ∈ ⨆ p ∈ {p | p ∈ P ∧ c p = t}, E p := by
  have hsplit : (⨆ p ∈ P, E p) ≤
      (⨆ p ∈ {p | p ∈ P ∧ c p = t}, E p) ⊔ ⨆ p ∈ {p | p ∈ P ∧ c p ≠ t}, E p := by
    refine iSup₂_le fun p hp => ?_
    by_cases h : c p = t
    · exact le_trans (le_iSup₂_of_le p ⟨hp, h⟩ le_rfl) le_sup_left
    · exact le_trans (le_iSup₂_of_le p ⟨hp, h⟩ le_rfl) le_sup_right
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (hsplit hz)
  have hu' : f u ∈ L t :=
    (iSup₂_le fun p hp => hp.2 ▸ hle p hp.1 :
      (⨆ p ∈ {p | p ∈ P ∧ c p = t}, E p) ≤ (L t).comap f) hu
  have hv' : f v ∈ ⨆ (s : β) (_ : s ≠ t), L s := by
    refine (iSup₂_le fun p hp w hw => ?_ : (⨆ p ∈ {p | p ∈ P ∧ c p ≠ t}, E p) ≤
      (⨆ (s : β) (_ : s ≠ t), L s).comap f) hv
    exact Submodule.mem_iSup_of_mem (c p) (Submodule.mem_iSup_of_mem hp.2 (hle p hp.1 hw))
  rw [map_add] at hzt
  have h0 := Submodule.disjoint_def.1 (hL t) (f v) ((Submodule.add_mem_iff_right _ hu').1 hzt) hv'
  rw [hf (h0.trans (map_zero f).symm), add_zero]
  exact hu

/-- When members of an independent family lie in those of a second one, a finite sum of the first
meets a member of the second in the sum of those inside it. -/
theorem iSup_finset_inf_eq {β : Type*} {L : β → Submodule K M} (hL : iSupIndep L) (c : α → β)
    (hle : ∀ i, G i ≤ L (c i)) (s : Finset α) (t : β) [DecidablePred fun i => c i = t] :
    (⨆ i : s, G i.1) ⊓ L t = ⨆ i : {i // i ∈ s.filter fun i => c i = t}, G i.1 := by
  simp only [iSup_subtype, Finset.mem_filter]
  refine le_antisymm (fun z hz => ?_) (iSup₂_le fun i hi =>
    le_inf (le_iSup₂_of_le i hi.1 le_rfl) ((hle i).trans_eq (congrArg L hi.2)))
  exact mem_biSup_of_apply_mem (P := (s : Set α)) hL (f := LinearMap.id)
    Function.injective_id c (fun i _ => hle i) t hz.1 hz.2

end Subspaces

/-- The Cauchy product of two families of eigenvalues. -/
def cauchy (s s' : J × ℕ → K) : J × ℕ → K :=
  fun x => ∑ st ∈ Finset.HasAntidiagonal.antidiagonal x.2, s (x.1, st.1) * s' (x.1, st.2)

/-- The Cauchy product of two families of maps. -/
noncomputable def cauchyMap (a : J × ℕ → End K V) (b : J × ℕ → End K W) (x : J × ℕ) :
    End K (V ⊗[K] W) :=
  ∑ st ∈ Finset.HasAntidiagonal.antidiagonal x.2,
    TensorProduct.map (a (x.1, st.1)) (b (x.1, st.2))

/-- A tensor product of stable subspaces is stable under the Cauchy products. -/
theorem cauchyMap_apply_mem {U : Submodule K V} {U' : Submodule K W}
    (hU : ∀ x, ∀ v ∈ U, a x v ∈ U) (hU' : ∀ x, ∀ v ∈ U', b x v ∈ U') (x : J × ℕ)
    {z : V ⊗[K] W} (hz : z ∈ LinearMap.range (mapIncl U U')) :
    cauchyMap a b x z ∈ LinearMap.range (mapIncl U U') := by
  obtain ⟨w, rfl⟩ := hz
  refine ⟨cauchyMap (fun y => (a y).restrict (hU y)) (fun y => (b y).restrict (hU' y)) x w, ?_⟩
  simp only [cauchyMap, mapIncl, LinearMap.sum_apply, map_sum, TensorProduct.map_map]
  rfl

/-- On a finite-dimensional stable subspace of generalised eigenvectors a restricted map minus
its eigenvalue is nilpotent. -/
theorem isNilpotent_restrict_sub_smul_of_le {X : Type*} {f : X → End K V} {U : Submodule K V}
    [FiniteDimensional K U] (hU : ∀ x, ∀ v ∈ U, f x v ∈ U) {s : X → K}
    (hs : U ≤ ⨅ x, (f x).maxGenEigenspace (s x)) (x : X) :
    IsNilpotent ((f x).restrict (hU x) - s x • 1) := by
  refine ⟨finrank K U, LinearMap.ext fun w => Subtype.ext ?_⟩
  have hpow : ∀ (k : ℕ) (w : U), ((((f x).restrict (hU x) - s x • 1) ^ k) w : V) =
      ((f x - s x • 1) ^ k) w := fun k => by
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w
      rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ih]
      rfl
  rw [hpow]
  exact pow_finrank_apply_eq_zero hU w.2 (hs w.2) x

/-- A tensor product of spaces of generalised eigenvectors has the Cauchy product as eigenvalues. -/
theorem range_mapIncl_le_maxGenEigenspace (ha : ∀ x y, Commute (a x) (a y))
    (hb : ∀ x y, Commute (b x) (b y)) {U : Submodule K V} {U' : Submodule K W}
    [FiniteDimensional K U] [FiniteDimensional K U'] (hU : ∀ x, ∀ v ∈ U, a x v ∈ U)
    (hU' : ∀ x, ∀ v ∈ U', b x v ∈ U') {s s' : J × ℕ → K}
    (hs : U ≤ ⨅ x, (a x).maxGenEigenspace (s x)) (hs' : U' ≤ ⨅ x, (b x).maxGenEigenspace (s' x)) :
    LinearMap.range (mapIncl U U') ≤ ⨅ x, (cauchyMap a b x).maxGenEigenspace (cauchy s s' x) := by
  rintro _ ⟨u, rfl⟩
  rw [Submodule.mem_iInf]
  intro x
  have hA := fun y => isNilpotent_restrict_sub_smul_of_le hU hs y
  have hB := fun y => isNilpotent_restrict_sub_smul_of_le hU' hs' y
  refine apply_mem_maxGenEigenspace_of_isNilpotent (mapIncl U U') (fun w => ?_)
    (isNilpotent_sum_map_sub_smul (fun x y => LinearMap.restrict_commute (ha x y) (hU x) (hU y))
      (fun x y => LinearMap.restrict_commute (hb x y) (hU' x) (hU' y)) hA hB x.1 x.2)
    u
  simp only [cauchyMap, mapIncl, LinearMap.sum_apply, map_sum, TensorProduct.map_map]
  rfl

/-- **The spectrum of a triangular family on a tensor product.** -/
theorem finrank_inf_iInf_maxGenEigenspace_of_triangular_tensor [IsAlgClosed K] [PartialOrder Q]
    (ha : ∀ x y, Commute (a x) (a y)) (hb : ∀ x y, Commute (b x) (b y))
    (hA : iSupIndep A) (hAtop : ⨆ i, A i = ⊤) (hB : iSupIndep B) (hBtop : ⨆ j, B j = ⊤)
    (hAfin : ∀ i, FiniteDimensional K (A i)) (hBfin : ∀ j, FiniteDimensional K (B j))
    (haA : ∀ i x, ∀ v ∈ A i, a x v ∈ A i) (hbB : ∀ j x, ∀ v ∈ B j, b x v ∈ B j)
    (hAr : ∀ i, A i ≤ ⨅ x, (a x).maxGenEigenspace (r i x))
    (hBr : ∀ j, B j ≤ ⨅ x, (b x).maxGenEigenspace (r' j x))
    {f : J × ℕ → End K (V ⊗[K] W)} (hf : ∀ x y, Commute (f x) (f y))
    (S : Finset (ι × κ)) (deg : ι → Q)
    (htri : ∀ p ∈ S, ∀ x, ∀ z ∈ LinearMap.range (mapIncl (A p.1) (B p.2)),
      f x z - cauchyMap a b x z ∈ ⨆ p' ∈ {p' : ι × κ | p' ∈ S ∧ deg p.1 < deg p'.1},
        LinearMap.range (mapIncl (A p'.1) (B p'.2)))
    (t : J × ℕ → K) [DecidablePred fun p : ι × κ => cauchy (r p.1) (r' p.2) = t] :
    finrank K ↥((⨆ p : S, LinearMap.range (mapIncl (A p.1.1) (B p.1.2))) ⊓
        ⨅ x, (f x).maxGenEigenspace (t x)) =
      ∑ p ∈ S with cauchy (r p.1) (r' p.2) = t, finrank K (A p.1) * finrank K (B p.2) := by
  classical
  set E : ι × κ → Submodule K (V ⊗[K] W) := fun p => LinearMap.range (mapIncl (A p.1) (B p.2))
    with hEdef
  set U := ⨆ p : S, E p.1 with hU
  have : ∀ p : S, FiniteDimensional K (E p.1) := fun p => Module.Finite.range _
  have hE : iSupIndep E := iSupIndep_range_mapIncl hA hAtop hB hBtop
  set g := cauchyMap a b with hg
  have hgE : ∀ p x, ∀ z ∈ E p, g x z ∈ E p := fun p x _ hz =>
    cauchyMap_apply_mem (haA p.1) (hbB p.2) x hz
  have hgcomm : ∀ x y, Commute (g x) (g y) := commute_sum_map ha hb
  have hElt : ∀ (q : Q), (⨆ p' ∈ {p' : ι × κ | p' ∈ S ∧ q < deg p'.1}, E p') ≤ U := fun q =>
    iSup₂_le fun p' hp' => le_iSup_of_le (⟨p', hp'.1⟩ : S) le_rfl
  have hgU : ∀ x, ∀ z ∈ U, g x z ∈ U := fun x => show U ≤ U.comap (g x) from
    iSup_le fun p z hz => Submodule.mem_iSup_of_mem p (hgE p.1 x z hz)
  have hfU : ∀ x, ∀ z ∈ U, f x z ∈ U := fun x => show U ≤ U.comap (f x) from
    iSup_le fun p z hz => by
      rw [Submodule.mem_comap, ← sub_add_cancel (f x z) (g x z)]
      exact add_mem (hElt _ (htri p.1 p.2 x z hz)) (Submodule.mem_iSup_of_mem p (hgE p.1 x z hz))
  -- the grading by the degree of the first factor
  set H : Q → Submodule K (V ⊗[K] W) := fun d => ⨆ p ∈ {p : ι × κ | p ∈ S ∧ deg p.1 = d}, E p
  have hHU : ∀ d, H d ≤ U := fun d => iSup₂_le fun p hp => le_iSup_of_le (⟨p, hp.1⟩ : S) le_rfl
  have hHind : iSupIndep H := fun d => Disjoint.mono_right
    (iSup₂_le fun d' hd' => iSup₂_le fun p hp => le_iSup₂_of_le p
      (show p ∈ {p : ι × κ | deg p.1 ≠ d} from hp.2.trans_ne hd') le_rfl)
    (hE.disjoint_biSup_biSup' (Set.disjoint_left.2 fun p hp hp' => hp' hp.2)
      (S.finite_toSet.subset fun p hp => hp.1))
  have hHtop : ⨆ d, H d = U := le_antisymm (iSup_le hHU) (iSup_le fun p =>
    le_iSup_of_le (deg p.1.1) (le_iSup₂_of_le p.1 ⟨p.2, rfl⟩ le_rfl))
  have hgH : ∀ x d, ∀ z ∈ H d, g x z ∈ H d := fun x d => show H d ≤ (H d).comap (g x) from
    iSup₂_le fun p hp z hz => Submodule.mem_iSup_of_mem p
      (Submodule.mem_iSup_of_mem hp (hgE p x z hz))
  have hfgH : ∀ x d, ∀ z : U, (z : V ⊗[K] W) ∈ H d →
      (f x).restrict (hfU x) z - (g x).restrict (hgU x) z ∈
        ⨆ d' ∈ Set.Ioi d, (H d').comap U.subtype := by
    intro x d z hz
    have h : (f x - g x) z ∈ ⨆ d' ∈ Set.Ioi d, H d' := by
      refine (iSup₂_le fun p hp w hw => ?_ :
        H d ≤ (⨆ d' ∈ Set.Ioi d, H d').comap (f x - g x)) hz
      rw [Submodule.mem_comap, LinearMap.sub_apply]
      refine (iSup₂_le fun p' hp' => ?_ :
        (⨆ p' ∈ {p' : ι × κ | p' ∈ S ∧ deg p.1 < deg p'.1}, E p') ≤ _) (htri p hp.1 x w hw)
      exact le_iSup₂_of_le (deg p'.1) (show d < deg p'.1 from hp.2 ▸ hp'.2)
        (le_iSup₂_of_le p' ⟨hp'.1, rfl⟩ le_rfl)
    have hmap : (⨆ d' ∈ Set.Ioi d, (H d').comap U.subtype).map U.subtype =
        ⨆ d' ∈ Set.Ioi d, H d' := by
      simp only [Submodule.map_iSup, Submodule.map_comap_subtype, inf_eq_right.2 (hHU _)]
    rw [← hmap] at h
    obtain ⟨w, hw, he⟩ := h
    exact (Subtype.ext he : w = (f x).restrict (hfU x) z - (g x).restrict (hgU x) z) ▸ hw
  have key := finrank_iInf_maxGenEigenspace_of_triangular
    (fun x y => LinearMap.restrict_commute (hf x y) (hfU x) (hfU y))
    (fun x y => LinearMap.restrict_commute (hgcomm x y) (hgU x) (hgU y))
    (iSupIndep_comap_subtype hHind hHU)
    (iSup_comap_subtype_eq_top hHtop) (fun x d z hz => hgH x d z hz) hfgH t
  rw [U.inf_iInf_maxGenEigenspace_of_forall_mapsTo f hfU, Submodule.finrank_map_subtype_eq, key,
    ← Submodule.finrank_map_subtype_eq U, ← U.inf_iInf_maxGenEigenspace_of_forall_mapsTo g hgU]
  -- the spectrum of the Cauchy products
  have hEg : ∀ p, E p ≤ ⨅ x, (g x).maxGenEigenspace (cauchy (r p.1) (r' p.2) x) := fun p =>
    range_mapIncl_le_maxGenEigenspace ha hb (haA p.1) (hbB p.2) (hAr p.1) (hBr p.2)
  have hsup := iSup_finset_inf_eq (iSupIndep_iInf_maxGenEigenspace_of_commute hgcomm)
    (fun p : ι × κ => cauchy (r p.1) (r' p.2)) hEg S t
  rw [hsup, finrank_iSup_finset hE _ fun p _ => Module.Finite.range _]
  exact Finset.sum_congr rfl fun p _ => finrank_range_mapIncl _ _

end GarsideBaxter.QChar
