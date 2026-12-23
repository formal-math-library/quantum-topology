/-
Chain maps that commute with conjugation involutions up to homotopy.
-/
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.VertexMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.Degrees

/-!
# Intertwiners

An intertwiner is a chain map of the complexes at two vertices, of two manifolds, that has a degree
and commutes with conjugation involutions up to homotopy.  Naturality maps of degree zero are
intertwiners, and local maps for the correction terms.  By composition with them an intertwiner
between two vertices gives one between any two graded vertices.

## Main definitions

* `FurtherProofs.FloerNaturality.IsIntertwiner`: the property.
* `FurtherProofs.FloerNaturality.HasIntertwiner`: one of degree zero that keeps a tower.

## Main results

* `FurtherProofs.FloerNaturality.HasIntertwiner.exists_isIntertwiner`: change of vertices.
* `FurtherProofs.FloerNaturality.exists_isLocalMap_of_isNaturalityMap`: local maps.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis StatementNotions
open FloerTheory.InvolutiveCobordism (hasDegree_comp apply_pow hasDegree_iff hasDegree_iff_self
  isHomogeneous_chainU isHomogeneous_chainDifferential commute_chainU)
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FurtherProofs.FloerNaturality

section Intertwiner

variable {X X' X'' : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}
  {s'' : X''.SpinClass} {deg : DegreeFamily}

/-- The map `F` of the complexes at two vertices is an *intertwiner* of degree `k`. -/
structure IsIntertwiner (deg : DegreeFamily) (k : ℚ) (n : FloerVertex X f s)
    (m : FloerVertex X' f s') (F : n.Chains →ₗ[ZMod 2] m.Chains) : Prop where
  /-- It is an equivariant chain map. -/
  chainMap : IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential F
  /-- It commutes with the conjugation involutions up to homotopy. -/
  natural : ∀ ι ι', IsConjugationInvolution n n ι → IsConjugationInvolution m m ι' →
    n.AreHomotopic m (F ∘ₗ ι) (ι' ∘ₗ F)
  /-- It has the degree `k`. -/
  degree : n.HasDegree deg m k F

/-- Some intertwiner of degree zero between graded vertices keeps a cycle from being torsion. -/
def HasIntertwiner (deg : DegreeFamily) (s : X.SpinClass) (s' : X'.SpinClass) : Prop :=
  ∃ (n : FloerVertex X Flavour.minus s) (m : FloerVertex X' Flavour.minus s')
    (F : n.Chains →ₗ[ZMod 2] m.Chains), (∃ gr c, n.IsMinusGrading deg gr c) ∧
      (∃ gr c, m.IsMinusGrading deg gr c) ∧ IsIntertwiner deg 0 n m F ∧
      ∃ x, n.chainDifferential x = 0 ∧
        ∀ k : ℕ, (m.chainU ^ k) (F x) ∉ LinearMap.range m.chainDifferential

/-- **Intertwiners compose.** -/
theorem IsIntertwiner.comp {n : FloerVertex X f s} {m : FloerVertex X' f s'}
    {l : FloerVertex X'' f s''} {k k' : ℚ} {F : n.Chains →ₗ[ZMod 2] m.Chains}
    {G : m.Chains →ₗ[ZMod 2] l.Chains} (hF : IsIntertwiner deg k n m F)
    (hG : IsIntertwiner deg k' m l G) (hm : ∃ ι, IsConjugationInvolution m m ι) :
    IsIntertwiner deg (k + k') n l (G ∘ₗ F) := by
  obtain ⟨ι', hι'⟩ := hm
  refine ⟨hG.chainMap.comp hF.chainMap, fun ι ι'' hι hι'' => ?_,
    hasDegree_comp hF.degree hG.degree⟩
  exact (hF.natural ι ι' hι hι').comp_left hG.chainMap |>.trans
    ((hG.natural ι' ι'' hι' hι'').comp_right hF.chainMap)

/-- A map of degree zero homotopic to a naturality map is an intertwiner. -/
theorem isIntertwiner_of_isNaturalityMap (S : HasNaturalityMaps f s)
    (hs : SmoothEulerStructure.conj s = s) {n m : FloerVertex X f s}
    {Φ Φ₀ : n.Chains →ₗ[ZMod 2] m.Chains} (hΦ : IsNaturalityMap n m Φ)
    (he : n.AreHomotopic m Φ Φ₀) (h0 : n.HasDegree deg m 0 Φ₀) : IsIntertwiner deg 0 n m Φ₀ :=
  ⟨he.2.1, fun _ _ hι hι' =>
    ((he.symm.comp_right (areHomotopic_of_isConjugationInvolution hs S hι hι).1).trans
      (areHomotopic_comp_isConjugationInvolution hs S S hι hι' hΦ hΦ)).trans
        (he.comp_left (areHomotopic_of_isConjugationInvolution hs S hι' hι').1), h0⟩

end Intertwiner

variable {X X' : BasedThreeManifold} {s : X.SpinClass} {s' : X'.SpinClass} {deg : DegreeFamily}
  (hdeg : IsAbsoluteGrading deg)
include hdeg

/-- **Change of vertices**: an intertwiner of degree zero that keeps a cycle from being torsion
gives one between any two graded vertices of the two manifolds. -/
theorem HasIntertwiner.exists_isIntertwiner (h : HasIntertwiner deg s s')
    (hs : SmoothEulerStructure.conj s = s) (hs' : SmoothEulerStructure.conj s' = s')
    (S : HasNaturalityMaps Flavour.minus s) (S' : HasNaturalityMaps Flavour.minus s')
    {n : FloerVertex X Flavour.minus s} {m : FloerVertex X' Flavour.minus s'}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    {gr' : m.diagram.spinGenerators s' × Flavour.minus.levels → ℤ} {c' : ℚ}
    (g : n.IsMinusGrading deg gr c) (g' : m.IsMinusGrading deg gr' c') :
    ∃ G : n.Chains →ₗ[ZMod 2] m.Chains, IsIntertwiner deg 0 n m G ∧
      ∃ y, n.chainDifferential y = 0 ∧
        ∀ j : ℕ, (m.chainU ^ j) (G y) ∉ LinearMap.range m.chainDifferential := by
  obtain ⟨n₀, n₁, F, ⟨_, _, g₀⟩, ⟨_, _, g₁⟩, hF, x, hx, hnt⟩ := h
  have ht := FloerTheory.TorsionGrading.hasTorsionChernClass_of_conj_eq X.orientation hs
  have ht' := FloerTheory.TorsionGrading.hasTorsionChernClass_of_conj_eq X'.orientation hs'
  obtain ⟨Φ, hΦ⟩ := S.exists_map n n₀
  obtain ⟨Φ₀, he, h0⟩ := exists_hasDegree_zero_of_isNaturalityMap hdeg ht S g g₀ hΦ
  obtain ⟨Θ, hΘ⟩ := S'.exists_map n₁ m
  obtain ⟨Θ₀, he', h0'⟩ := exists_hasDegree_zero_of_isNaturalityMap hdeg ht' S' g₁ g' hΘ
  obtain ⟨Ψ, hΨ⟩ := S.exists_map n₀ n
  obtain ⟨Ω, hΩ⟩ := S'.exists_map m n₁
  obtain ⟨-, hΨc, -, hΦΨ⟩ := S.isHomotopyInverse hΦ hΨ
  obtain ⟨-, hΩc, hΩΘ, -⟩ := S'.isHomotopyInverse hΘ hΩ
  obtain ⟨-, -, H, -, hH⟩ := (he.symm.comp_right hΨc).trans hΦΨ
  obtain ⟨-, -, H', hH'U, hH'⟩ := (he'.symm.comp_left hΩc).trans hΩΘ
  have hG := ((isIntertwiner_of_isNaturalityMap S hs hΦ he h0).comp hF
    (exists_isConjugationInvolution hs S rfl)).comp
      (isIntertwiner_of_isNaturalityMap S' hs' hΘ he' h0')
        (exists_isConjugationInvolution hs' S' rfl)
  rw [add_zero, add_zero] at hG
  refine ⟨_, hG, Ψ x, ?_, fun j hj => hnt j ?_⟩
  · rw [← LinearMap.comp_apply, ← hΨc.2, LinearMap.comp_apply, hx, map_zero]
  -- the image differs from that of `x` by a boundary, and `Ω` brings it back
  obtain ⟨w, hw⟩ := hj
  have e₀ : Φ₀ (Ψ x) = x + n₀.chainDifferential (H x) := by
    have h := LinearMap.congr_fun hH x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.add_apply,
      hx, map_zero, add_zero] at h
    rw [← h, add_sub_cancel]
  have hFx : n₁.chainDifferential (F x) = 0 := by
    rw [← LinearMap.comp_apply, ← hF.chainMap.2, LinearMap.comp_apply, hx, map_zero]
  have e₁ : ∀ z, n₁.chainDifferential z = 0 →
      Ω (Θ₀ z) = z + n₁.chainDifferential (H' z) := fun z hz => by
    have h := LinearMap.congr_fun hH' z
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.add_apply,
      hz, map_zero, add_zero] at h
    rw [← h, add_sub_cancel]
  refine ⟨Ω w - (n₁.chainU ^ j) (H' (F x)) - (n₁.chainU ^ j) (Ω (Θ₀ (F (H x)))), ?_⟩
  have hwΩ : n₁.chainDifferential (Ω w) = Ω ((m.chainU ^ j) (Θ₀ (F (Φ₀ (Ψ x))))) := by
    rw [← LinearMap.comp_apply, ← hΩc.2, LinearMap.comp_apply, hw]
    simp only [LinearMap.comp_apply]
  have hpow : ∀ v, n₁.chainDifferential ((n₁.chainU ^ j) v) =
      (n₁.chainU ^ j) (n₁.chainDifferential v) := fun v =>
    apply_pow (F := n₁.chainDifferential)
      (FloerTheory.GenericPaths.chainU_mul_chainDifferential n₁).symm j v
  rw [map_sub, map_sub, hwΩ, hpow, hpow, apply_pow hΩc.1, e₀, map_add, map_add, map_add, map_add,
    e₁ _ hFx, ← LinearMap.comp_apply (f := F), hF.chainMap.2, LinearMap.comp_apply,
    ← LinearMap.comp_apply (f := Θ₀), he'.2.1.2, LinearMap.comp_apply,
    ← LinearMap.comp_apply (f := Ω), hΩc.2, LinearMap.comp_apply, map_add]
  abel

/-- **Naturality maps give local maps** between graded vertices over a rational homology sphere. -/
theorem exists_isLocalMap_of_isNaturalityMap
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    (hs : SmoothEulerStructure.conj s = s) (S : HasNaturalityMaps Flavour.minus s)
    {n m : FloerVertex X Flavour.minus s}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    {gr' : m.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c' : ℚ}
    (h : n.IsMinusGrading deg gr c) (h' : m.IsMinusGrading deg gr' c') {k : ℤ} (hc : c = c' + k)
    {ι : n.Chains →ₗ[ZMod 2] n.Chains} {ι' : m.Chains →ₗ[ZMod 2] m.Chains}
    (hι : IsConjugationInvolution n n ι) (hι' : IsConjugationInvolution m m ι')
    (hι0 : n.HasDegree deg n 0 ι) (hι0' : m.HasDegree deg m 0 ι') :
    ∃ Φ K, Involutive.LocalMap.IsLocalMap n.chainU n.chainDifferential ι gr
      m.chainU m.chainDifferential ι' gr' k Φ K := by
  have ht := hasTorsionChernClass_of_isRationalHomologySphere X.orientation hY s
  obtain ⟨Φ, hΦ⟩ := S.exists_map n m
  obtain ⟨Φ₀, he, h0⟩ := exists_hasDegree_zero_of_isNaturalityMap hdeg ht S h h' hΦ
  have hΦ₀ : IsHomogeneous gr gr' k Φ₀ := by
    simpa using (hasDegree_iff h h' hc (k := 0) Φ₀).1 (by exact_mod_cast h0)
  have hιh : IsHomogeneous gr gr 0 ι := (hasDegree_iff_self h ι).1 (by exact_mod_cast hι0)
  have hι'h : IsHomogeneous gr' gr' 0 ι' := (hasDegree_iff_self h' ι').1 (by exact_mod_cast hι0')
  have hnat := (isIntertwiner_of_isNaturalityMap S hs hΦ he h0).natural ι ι' hι hι'
  obtain ⟨K, hK, hKU, hKe⟩ := Involutive.exists_homotopy_of_areEquivariantlyHomotopic
    (isHomogeneous_chainU h) (isHomogeneous_chainU h') (isHomogeneous_chainDifferential hY h)
    (isHomogeneous_chainDifferential hY h')
    (zero_add k ▸ Involutive.LocalMap.isHomogeneous_comp hιh hΦ₀)
    (add_zero k ▸ Involutive.LocalMap.isHomogeneous_comp hΦ₀ hι'h) hnat
  obtain ⟨Ψ, hΨ⟩ := S.exists_map m n
  obtain ⟨-, hΨc, hl, hr⟩ := S.isHomotopyInverse hΦ hΨ
  obtain ⟨-, -, H, -, hH⟩ := ((he.symm.comp_left hΨc).trans hl)
  obtain ⟨-, -, H', -, hH'⟩ := ((he.symm.comp_right hΨc).trans hr)
  obtain ⟨hfU, hfδ⟩ := he.2.1
  refine ⟨Φ₀, K, Involutive.LocalMap.IsLocalMap.of_homotopyEquiv (g := Ψ) (H := H) (H' := H')
    (commute_chainU hY h) (LinearMap.congr_fun hfU) hKU (LinearMap.congr_fun hfδ)
    (LinearMap.congr_fun hΨc.1) (LinearMap.congr_fun hΨc.2) hKe hΦ₀ hK
    (fun v => ?_) fun v => ?_⟩
  · exact (ZModModule.sub_eq_add (Ψ (Φ₀ v)) v).symm.trans (LinearMap.congr_fun hH v)
  · exact (ZModModule.sub_eq_add (Φ₀ (Ψ v)) v).symm.trans (LinearMap.congr_fun hH' v)

end FurtherProofs.FloerNaturality

end
