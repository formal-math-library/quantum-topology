/-
The class of the last component of a link in the abelianised group of the other components.
-/
import Canon.Lemmas.FurtherTheorems.Torres.Homology
import Canon.Lemmas.FurtherTheorems.TorresFormula.LinkingNumber

/-!
# Linking numbers as the class of a component

Let `L` be a link in an oriented integral homology 3-sphere and let `ψ` be the homomorphism to `ℤᵐ`
of the group of the first `m` components that counts meridians.  The coordinates of its value on the
last component are the linking numbers with this component: the `i`-th coordinate kills the
meridians of the components other than the `i`-th, so it factors through the group of the `i`-th
component.

## Main results

* `FurtherTheorems.Torres.apply_eq_of_isLinkingNumber`
-/

open scoped Manifold ContDiff
open FundamentalGroup Knot FurtherTheorems.TorresFormula

noncomputable section

namespace FurtherTheorems.Torres

section Component

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [PathConnectedSpace M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- **The group of one component.**  A homomorphism from the group of a link that kills the
meridians of the other components factors through the group of the `i`-th component. -/
theorem exists_monoidHom_comp_map_complementInclusion (T : Tube L) (i : Fin n) {x : L.complement}
    {G : Type*} [Group G] (φ : FundamentalGroup L.complement x →* G)
    (hφ : ∀ j, j ≠ i → KillsLoop φ (meridianCurve T j)) :
    ∃ ψ : FundamentalGroup ↥(Set.range (L i))ᶜ (L.complementInclusion i x) →* G,
      ψ.comp (FundamentalGroup.map (L.complementInclusion i) x) = φ := by
  let e : Fin 1 ↪ Fin n := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩
  obtain ⟨ψ, hψ⟩ := exists_monoidHom_comp_map_sublinkInclusion T e φ fun j hj =>
    hφ j fun h => hj ⟨0, h.symm⟩
  let h : (L.sublink e).complement ≃ₜ ↥(Set.range (L i))ᶜ := Homeomorph.setCongr <| by
    ext y
    rw [SetLike.mem_coe, Link.mem_complement]
    exact ⟨fun h ⟨t, ht⟩ => h 0 t ht, fun h _ t ht => h ⟨t, ht⟩⟩
  obtain ⟨ψ', hψ'⟩ := exists_monoidHom_comp_map_homeomorph h ψ
  refine ⟨ψ', MonoidHom.ext fun c => ?_⟩
  rw [← hψ, ← hψ']
  induction c using Quotient.inductionOn with
  | _ l => rfl

/-- A homomorphism to `ℤⁿ` that counts meridians has as `i`-th coordinate the exponent of the class
in the first homology of the complement of the `i`-th component. -/
theorem toAdd_apply_eq_of_meridianHomology_zpow (T : Tube L) {x : L.complement}
    {ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ)}
    (hψ : ∀ i g, RepresentsLoop g (meridianCurve T i) →
      ψ g = Multiplicative.ofAdd (Pi.single i 1))
    {g : FundamentalGroup L.complement x} {γ : C(Circle, L.complement)} (hg : RepresentsLoop g γ)
    (i : Fin n) {d : FundamentalGroup ↥(Set.range (L i))ᶜ (T.framingBase i)}
    (hd : RepresentsLoop d ((L.complementInclusion i).comp γ)) {l : ℤ}
    (hl : Abelianization.of d = T.meridianHomology i ^ l) : (ψ g).toAdd i = l := by
  let χ : FundamentalGroup L.complement x →* Multiplicative ℤ :=
    (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) i)).comp ψ
  have hχ : ∀ j c, RepresentsLoop c (meridianCurve T j) →
      χ c = Multiplicative.ofAdd ((Pi.single j 1 : Fin n → ℤ) i) := fun j c hc =>
    congrArg (fun v : Multiplicative (Fin n → ℤ) => Multiplicative.ofAdd (v.toAdd i)) (hψ j c hc)
  obtain ⟨Φ, hΦ⟩ := exists_monoidHom_comp_map_complementInclusion T i χ fun j hj c hc => by
    rw [hχ j c hc, Pi.single_eq_of_ne hj.symm, ofAdd_zero]
  have : PathConnectedSpace ↥(Set.range (L i))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range i)
  let q : Path (L.complementInclusion i x) (T.framingBase i) := PathConnectedSpace.somePath _ _
  let Φ' := Φ.comp (fundamentalGroupMulEquivOfPath q).symm.toMonoidHom
  have hΦ' : ∀ {c δ d}, RepresentsLoop c δ → RepresentsLoop d ((L.complementInclusion i).comp δ) →
      Φ' d = χ c := fun {c δ d} hc hd =>
    (RepresentsLoop.map_eq Φ' hd ((representsLoop_mulEquivOfPath_iff q).2 (hc.map _))).trans
      ((congrArg Φ ((fundamentalGroupMulEquivOfPath q).symm_apply_apply _)).trans
        (DFunLike.congr_fun hΦ c))
  have := isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  obtain ⟨c, hc⟩ := exists_representsLoop x (meridianCurve T i)
  have h1 : Φ' (fromPath (Path.Homotopic.Quotient.mk (T.meridianLoop i))) =
      Multiplicative.ofAdd 1 := by
    rw [hΦ' hc (representsLoop_fromPath _ _ fun s => Subtype.ext ?_), hχ i c hc, Pi.single_eq_same]
    show T i (0, ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ)) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I))
    rw [Circle.coe_exp]
    simp
  have h2 : χ g = Multiplicative.ofAdd 1 ^ l := by
    rw [← hΦ' hg hd, ← h1, ← Abelianization.lift_apply_of Φ' d, hl, map_zpow]
    rfl
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at h2
  exact congrArg Multiplicative.toAdd h2

end Component

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {m : ℕ} {o : Manifold.Orientation (𝓡 3) M} {L : Link (𝓡 3) M (m + 1)}
  {T : Tube L}

/-- **The class of the last component.**  The homomorphism that counts the meridians of the first
`m` components takes on the last component the linking numbers as value. -/
theorem apply_eq_of_isLinkingNumber (hT : T.PreservesOrientation o)
    {x : (L.sublink Fin.castSuccEmb).complement}
    {ψ : FundamentalGroup (L.sublink Fin.castSuccEmb).complement x →* Multiplicative (Fin m → ℤ)}
    (hψ : ∀ i g, RepresentsLoop g (meridianCurve (T.sublink Fin.castSuccEmb) i) →
      ψ g = Multiplicative.ofAdd (Pi.single i 1))
    {l : Fin m → ℤ} (hl : ∀ i : Fin m, IsLinkingNumber o L i.castSucc (Fin.last m) (l i))
    {γ : C(Circle, (L.sublink Fin.castSuccEmb).complement)}
    (hγ : ∀ t : ℝ, (γ (Circle.exp t) : M) = L (Fin.last m) t)
    {g : FundamentalGroup (L.sublink Fin.castSuccEmb).complement x} (hg : RepresentsLoop g γ) :
    ψ g = Multiplicative.ofAdd l := by
  apply Multiplicative.toAdd.injective
  funext i
  have h : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
  have := (hl i).1.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have : PathConnectedSpace ↥(Set.range (L i.castSucc))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range i.castSucc)
  let q : Path (Manifold3.linkingBase L h) (T.framingBase i.castSucc) :=
    PathConnectedSpace.somePath _ _
  exact toAdd_apply_eq_of_meridianHomology_zpow (T.sublink Fin.castSuccEmb) hψ hg i
    ((representsLoop_mulEquivOfPath_iff q).2
      (representsLoop_fromPath (Manifold3.componentLoop L h) _ fun s => Subtype.ext (hγ _)))
    ((hl i).abelianizationCongr_linkingHomology h hT q)

end FurtherTheorems.Torres
