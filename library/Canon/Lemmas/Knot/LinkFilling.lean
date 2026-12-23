/-
Filling components of a link back in: the fundamental groups of the complements of the sublinks
of a link with a tube.
-/
import Canon.Lemmas.Manifold3.SurgeryGroup
import Canon.Lemmas.Knot.SolidTorusWinding
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.KillsLoop
import Canon.Lemmas.Knot.LinkFilling.Basic

/-!
# Filling components of a link back in

Let `L` be a link with a tube `T` in a path-connected Hausdorff 3-manifold `M`.  For a finite set
`S` of components, `Knot.Link.complementOf L S` is the complement of the components in `S`.  If
`S'` is a subset of `S`, the complement of `S` lies in the complement of `S'`, which is obtained
from it by filling the solid tori of the components in `S` and not in `S'` back in.  On
fundamental groups this kills exactly the meridians of these components:

* `Knot.Tube.isPathConnected_complementOf`: the complement of any set of components is
  path-connected;
* `Knot.Tube.map_inclusionOf_surjective`: the inclusion of the complement of `S` into the
  complement of `S'` induces a surjection of fundamental groups;
* `Knot.Tube.exists_monoidHom_comp_map_inclusionOf`: a homomorphism from the fundamental group of
  the complement of `S` that is trivial on the meridians of the components in `S` and not in `S'`
  factors through the fundamental group of the complement of `S'`;
* `Knot.Tube.eq_one_of_forall_meridianOf`: in a simply connected manifold, a homomorphism from the
  fundamental group of the complement of `S` that is trivial on the meridians of all components
  in `S` is trivial.

The meridian of the `i`-th component is the closed curve `z ↦ T i (0, z)`, `z` on the unit
circle (`Knot.Tube.meridianOf`); a homomorphism is trivial on it when it kills this free loop
(`FundamentalGroup.KillsLoop`): it is trivial on every element of the fundamental group that
represents it, and these elements form a conjugacy class.  The proofs
remove one component at a time, in the open submanifold formed by the complement of the others,
where `Knot.Tube.exists_monoidHom_comp_map_eq` applies.
-/

open scoped Manifold ContDiff unitInterval
open Set FundamentalGroup

noncomputable section

namespace Knot

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

namespace Link

/-- The inclusion of the complement of the components in `S` into the complement of the
components in a subset `S'` of `S`. -/
def inclusionOf (L : Link (𝓡 3) M n) {S S' : Finset (Fin n)} (h : S' ⊆ S) :
    C(L.complementOf S, L.complementOf S') where
  toFun x := ⟨x.1, L.complementOf_anti h x.2⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

/-- The inclusion of the complement of the components in `S` into the complement of the
components in a subset does not move the points. -/
theorem coe_inclusionOf (L : Link (𝓡 3) M n) {S S' : Finset (Fin n)} (h : S' ⊆ S)
    (x : L.complementOf S) : (L.inclusionOf h x : M) = x := rfl

end Link

namespace Tube

variable {L : Link (𝓡 3) M n}

/-- The points of the solid tori of a tube off the cores lie in the complement of every set of
components. -/
theorem apply_mem_complementOf_of_ne_zero (T : Tube L) (S : Finset (Fin n)) (i : Fin n) (t : ℝ)
    {w : ℂ} (hw : w ≠ 0) : T i (t, w) ∈ L.complementOf S := by
  rw [Link.mem_complementOf]
  intro j _ s h
  rw [← T.core j s] at h
  exact hw (T.injective h).2.1.symm

/-- The meridian of the `i`-th solid torus of a tube, the closed curve `z ↦ T i (0, z)` for `z`
on the unit circle, as a closed curve in the complement of the components in `S`. -/
def meridianOf (T : Tube L) (S : Finset (Fin n)) (i : Fin n) : C(Circle, L.complementOf S) where
  toFun z := ⟨T i (0, z), T.apply_mem_complementOf_of_ne_zero S i 0 z.coe_ne_zero⟩
  continuous_toFun := Continuous.subtype_mk ((T.continuous i).comp (by fun_prop)) _

/-- The points of the meridian of the `i`-th solid torus of a tube. -/
theorem coe_meridianOf (T : Tube L) (S : Finset (Fin n)) (i : Fin n) (z : Circle) :
    (T.meridianOf S i z : M) = T i (0, z) := rfl

/-! ### Removing one component -/

/-- Every loop of the complement of the components in `S` other than `i` can be pushed off the
`i`-th component: the inclusion of the complement of the components in `S` induces a surjection
of fundamental groups. -/
theorem map_inclusionOf_erase_surjective (T : Tube L) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) (h : IsPathConnected (L.complementOf (S.erase i) : Set M))
    (b : L.complementOf S) :
    Function.Surjective
      (FundamentalGroup.map (L.inclusionOf (Finset.erase_subset i S)) b) := by
  have : PathConnectedSpace (L.complementOf (S.erase i)) :=
    isPathConnected_iff_pathConnectedSpace.1 h
  have hpc : IsPathConnected (Set.range (T.fillKnot S i 0))ᶜ :=
    (T.fillTube S i).isPathConnected_compl_range 0
  intro g
  obtain ⟨c, hc⟩ := (T.fillTube S i).map_subtypeVal_surjective 0 hpc (T.fillHomeomorph hi b) g
  obtain ⟨c', rfl⟩ := (FundamentalGroup.map_homeomorph_bijective (T.fillHomeomorph hi) b).2 c
  refine ⟨c', ?_⟩
  rw [← hc]
  induction c' using Quotient.inductionOn with
  | _ l => rfl

/-- **Filling one solid torus kills exactly its meridian.**  Let `i` be a component in `S`, and
let the complement of the other components in `S` be path-connected.  A homomorphism from the
fundamental group of the complement of the components in `S` that is trivial on the meridian of
the `i`-th component factors through the fundamental group of the complement of the other
components in `S`. -/
theorem exists_monoidHom_comp_map_inclusionOf_erase (T : Tube L) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ S) (h : IsPathConnected (L.complementOf (S.erase i) : Set M))
    {b : L.complementOf S} {G : Type*} [Group G]
    (φ : FundamentalGroup (L.complementOf S) b →* G)
    (hφ : KillsLoop φ (T.meridianOf S i)) :
    ∃ ψ : FundamentalGroup (L.complementOf (S.erase i))
        (L.inclusionOf (Finset.erase_subset i S) b) →* G,
      ψ.comp (FundamentalGroup.map (L.inclusionOf (Finset.erase_subset i S)) b) = φ := by
  have : PathConnectedSpace (L.complementOf (S.erase i)) :=
    isPathConnected_iff_pathConnectedSpace.1 h
  have hpc : IsPathConnected (Set.range (T.fillKnot S i 0))ᶜ :=
    (T.fillTube S i).isPathConnected_compl_range 0
  have : PathConnectedSpace ↥(Set.range (T.fillKnot S i 0))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 hpc
  let Φ : L.complementOf S ≃ₜ ↥(Set.range (T.fillKnot S i 0))ᶜ := T.fillHomeomorph hi
  let γ : C(Circle, ↥(Set.range (T.fillKnot S i 0))ᶜ) :=
    (Φ : C(L.complementOf S, ↥(Set.range (T.fillKnot S i 0))ᶜ)).comp (T.meridianOf S i)
  let δ : Path (Φ b) (γ 1) := PathConnectedSpace.somePath _ _
  let E : FundamentalGroup (L.complementOf S) b ≃*
      FundamentalGroup ↥(Set.range (T.fillKnot S i 0))ᶜ (Φ b) :=
    MulEquiv.ofBijective
      (FundamentalGroup.map (Φ : C(L.complementOf S, ↥(Set.range (T.fillKnot S i 0))ᶜ)) b)
      (FundamentalGroup.map_homeomorph_bijective Φ b)
  let φ' : FundamentalGroup ↥(Set.range (T.fillKnot S i 0))ᶜ (γ 1) →* G :=
    φ.comp (E.symm.toMonoidHom.comp (fundamentalGroupMulEquivOfPath δ).symm.toMonoidHom)
  have hμ : ∀ s : I, ((circleLoop γ s : ↥(Set.range (T.fillKnot S i 0))ᶜ) :
      L.complementOf (S.erase i)) =
      T.fillTube S i 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)) := by
    intro s
    apply Subtype.ext
    show T i (0, ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ)) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I))
    rw [Circle.coe_exp]
    push_cast
    rfl
  have hφ' : φ' (fromPath (Path.Homotopic.Quotient.mk (circleLoop γ))) = 1 := by
    apply hφ
    rw [← representsLoop_map_homeomorph_iff Φ]
    have h1 : FundamentalGroup.map (Φ : C(L.complementOf S, ↥(Set.range (T.fillKnot S i 0))ᶜ)) b
        (E.symm ((fundamentalGroupMulEquivOfPath δ).symm
          (fromPath (Path.Homotopic.Quotient.mk (circleLoop γ))))) =
        (fundamentalGroupMulEquivOfPath δ).symm
          (fromPath (Path.Homotopic.Quotient.mk (circleLoop γ))) := E.apply_symm_apply _
    refine h1 ▸ ⟨δ, ?_⟩
    rw [MulEquiv.apply_symm_apply]
  obtain ⟨ψ', hψ'⟩ :=
    (T.fillTube S i).exists_monoidHom_comp_map_eq 0 hpc (circleLoop γ) hμ φ' hφ'
  refine ⟨ψ'.comp (fundamentalGroupMulEquivOfPath (δ.map continuous_subtype_val)).toMonoidHom, ?_⟩
  ext c
  have h1 : FundamentalGroup.map (L.inclusionOf (Finset.erase_subset i S)) b c =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(Set.range (T.fillKnot S i 0))ᶜ, L.complementOf (S.erase i))) (Φ b) (E c) := by
    induction c using Quotient.inductionOn with
    | _ l => rfl
  have h2 := map_fundamentalGroupMulEquivOfPath (⟨Subtype.val, continuous_subtype_val⟩ :
    C(↥(Set.range (T.fillKnot S i 0))ᶜ, L.complementOf (S.erase i))) δ (E c)
  have h3 := DFunLike.congr_fun hψ' (fundamentalGroupMulEquivOfPath δ (E c))
  rw [MonoidHom.comp_apply] at h3
  show ψ' (fundamentalGroupMulEquivOfPath (δ.map continuous_subtype_val)
    (FundamentalGroup.map (L.inclusionOf (Finset.erase_subset i S)) b c)) = φ c
  rw [h1]
  refine (congrArg ψ' h2.symm).trans (h3.trans ?_)
  show φ (E.symm ((fundamentalGroupMulEquivOfPath δ).symm
    (fundamentalGroupMulEquivOfPath δ (E c)))) = φ c
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

/-! ### Removing several components -/

/-- The inclusions compose on the fundamental groups. -/
theorem map_map_inclusionOf (L : Link (𝓡 3) M n) {S S' S'' : Finset (Fin n)} (h : S' ⊆ S)
    (h' : S'' ⊆ S') {b : L.complementOf S} (c : FundamentalGroup (L.complementOf S) b) :
    FundamentalGroup.map (L.inclusionOf h') (L.inclusionOf h b)
      (FundamentalGroup.map (L.inclusionOf h) b c) =
        FundamentalGroup.map (L.inclusionOf (h'.trans h)) b c :=
  (FundamentalGroup.map_comp_apply (L.inclusionOf h') (L.inclusionOf h) b c).symm

/-- **Loops can be pushed off components of a link.**  For a tube around a link in a
path-connected Hausdorff 3-manifold and sets `S' ⊆ S` of components, the inclusion of the
complement of the components in `S` into the complement of the components in `S'` induces a
surjection of fundamental groups. -/
theorem map_inclusionOf_surjective [PathConnectedSpace M] (T : Tube L) {S S' : Finset (Fin n)}
    (h : S' ⊆ S) (b : L.complementOf S) :
    Function.Surjective (FundamentalGroup.map (L.inclusionOf h) b) := by
  induction hk : (S \ S').card generalizing S with
  | zero =>
    have hSS : S = S' :=
      Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hk)) h
    subst hSS
    intro g
    refine ⟨g, ?_⟩
    induction g using Quotient.inductionOn with
    | _ l => rfl
  | succ k ih =>
    obtain ⟨i, hi⟩ : (S \ S').Nonempty := Finset.card_pos.1 ((Nat.succ_pos _).trans_eq hk.symm)
    rw [Finset.mem_sdiff] at hi
    have h1 : S' ⊆ S.erase i := fun j hj =>
      Finset.mem_erase.2 ⟨fun hji => hi.2 (hji ▸ hj), h hj⟩
    have hk1 : (S.erase i \ S').card = k := by
      rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem (Finset.mem_sdiff.2 hi), hk]
      rfl
    have s1 := T.map_inclusionOf_erase_surjective hi.1 (T.isPathConnected_complementOf _) b
    have s2 := ih h1 (L.inclusionOf (Finset.erase_subset i S) b) hk1
    intro g
    obtain ⟨c, hc⟩ := s2 g
    obtain ⟨c', hc'⟩ := s1 c
    rw [← hc, ← hc']
    exact ⟨c', (map_map_inclusionOf L _ h1 c').symm⟩

/-- **Filling solid tori kills exactly their meridians.**  Let `T` be a tube around a link in a
path-connected Hausdorff 3-manifold and let `S' ⊆ S` be sets of components.  A homomorphism from
the fundamental group of the complement of the components in `S` that is trivial on the meridians
of the components in `S` and not in `S'` (on every element that represents the closed curve
`z ↦ T i (0, z)`) factors through the fundamental group of the complement of the components in
`S'`. -/
theorem exists_monoidHom_comp_map_inclusionOf [PathConnectedSpace M] (T : Tube L)
    {S S' : Finset (Fin n)} (h : S' ⊆ S) {b : L.complementOf S} {G : Type*} [Group G]
    (φ : FundamentalGroup (L.complementOf S) b →* G)
    (hφ : ∀ i ∈ S, i ∉ S' → KillsLoop φ (T.meridianOf S i)) :
    ∃ ψ : FundamentalGroup (L.complementOf S') (L.inclusionOf h b) →* G,
      ψ.comp (FundamentalGroup.map (L.inclusionOf h) b) = φ := by
  induction hk : (S \ S').card generalizing S with
  | zero =>
    have hSS : S = S' :=
      Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hk)) h
    subst hSS
    refine ⟨φ, ?_⟩
    ext c
    induction c using Quotient.inductionOn with
    | _ l => rfl
  | succ k ih =>
    obtain ⟨i, hi⟩ : (S \ S').Nonempty := Finset.card_pos.1 ((Nat.succ_pos _).trans_eq hk.symm)
    rw [Finset.mem_sdiff] at hi
    have h1 : S' ⊆ S.erase i := fun j hj =>
      Finset.mem_erase.2 ⟨fun hji => hi.2 (hji ▸ hj), h hj⟩
    have hk1 : (S.erase i \ S').card = k := by
      rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem (Finset.mem_sdiff.2 hi), hk]
      rfl
    obtain ⟨φ₁, hφ₁⟩ := T.exists_monoidHom_comp_map_inclusionOf_erase hi.1
      (T.isPathConnected_complementOf _) φ (hφ i hi.1 hi.2)
    have hkill : ∀ j ∈ S.erase i, j ∉ S' →
        KillsLoop φ₁ (T.meridianOf (S.erase i) j) := by
      intro j hj hj' g hg
      have : PathConnectedSpace (L.complementOf S) :=
        isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf S)
      obtain ⟨g₀, hg₀⟩ := exists_representsLoop b (T.meridianOf S j)
      have h2 : RepresentsLoop
          (FundamentalGroup.map (L.inclusionOf (Finset.erase_subset i S)) b g₀)
          (T.meridianOf (S.erase i) j) := hg₀.map (L.inclusionOf (Finset.erase_subset i S))
      obtain ⟨a, ha⟩ := isConj_iff.1 (h2.isConj hg)
      have h3 : φ₁ (FundamentalGroup.map (L.inclusionOf (Finset.erase_subset i S)) b g₀) = 1 := by
        have h4 := DFunLike.congr_fun hφ₁ g₀
        rw [MonoidHom.comp_apply] at h4
        rw [h4]
        exact hφ j (Finset.mem_of_mem_erase hj) hj' g₀ hg₀
      rw [← ha, map_mul, map_mul, map_inv, h3, mul_one, mul_inv_cancel]
    obtain ⟨ψ, hψ⟩ := ih h1 φ₁ hkill hk1
    refine ⟨ψ, ?_⟩
    ext c
    have e1 := DFunLike.congr_fun hψ
      (FundamentalGroup.map (L.inclusionOf (Finset.erase_subset i S)) b c)
    have e2 := DFunLike.congr_fun hφ₁ c
    rw [MonoidHom.comp_apply] at e1 e2
    rw [← e2, ← e1]
    exact congrArg ψ (map_map_inclusionOf L _ h1 c).symm

/-- **In a simply connected manifold the meridians generate.**  Let `T` be a tube around a link in
a simply connected Hausdorff 3-manifold and let `S` be a set of components.  A homomorphism from
the fundamental group of the complement of the components in `S` that is trivial on the meridians
of all components in `S` is trivial. -/
theorem eq_one_of_forall_meridianOf [SimplyConnectedSpace M] (T : Tube L) (S : Finset (Fin n))
    {b : L.complementOf S} {G : Type*} [Group G]
    (φ : FundamentalGroup (L.complementOf S) b →* G)
    (hφ : ∀ i ∈ S, KillsLoop φ (T.meridianOf S i))
    (g : FundamentalGroup (L.complementOf S) b) : φ g = 1 := by
  obtain ⟨ψ, hψ⟩ := T.exists_monoidHom_comp_map_inclusionOf (Finset.empty_subset S) φ
    fun i hi _ => hφ i hi
  have e : (L.complementOf ∅) ≃ₜ M :=
    (Homeomorph.setCongr L.coe_complementOf_empty).trans (Homeomorph.Set.univ M)
  have hsub : ∀ x : L.complementOf ∅, Subsingleton (FundamentalGroup (L.complementOf ∅) x) :=
    fun x => (map_homeomorph_bijective e x).1.subsingleton
  have := hsub (L.inclusionOf (Finset.empty_subset S) b)
  rw [← hψ, MonoidHom.comp_apply, Subsingleton.elim (FundamentalGroup.map _ b g) 1, map_one]

end Tube

end Knot
