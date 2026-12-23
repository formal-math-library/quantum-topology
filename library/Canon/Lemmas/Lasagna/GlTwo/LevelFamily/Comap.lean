/-
Level families pulled back along maps of parameters and space.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Cobordism

/-!
# Pulled back families

A smooth map `Φ` from an open set of `Q' × ℝ³` to `Q × ℝ³` along which the equations of a family
stay submersions pulls the family back.  A path cobordism depends only on the levels along the
path and their co-orientation, so it is one of every family with the same ones along another path.

## Main definitions and results

* `LevelFamily.comap`: the pulled back family.
* `LevelFamily.IsPathCobordism.congr`: path cobordisms of matching paths.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo.LevelFamily

variable {Q Q' : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup Q']
  [NormedSpace ℝ Q']

/-- A family pulled back along `Φ`, which is defined on the open set `O`, over the parameters
`dom`. -/
def comap (W : LevelFamily Q) (O : Set (Q' × R3)) (hO : IsOpen O) (Φ : Q' × R3 → Q × R3)
    (hΦ : ContDiffOn ℝ ∞ Φ O) (dom : Set Q') (hdom : IsOpen dom)
    (hmaps : ∀ p ∈ O, p.1 ∈ dom → (Φ p).1 ∈ W.dom)
    (hsurj : ∀ U g, W.IsEquation U g → ∀ p ∈ O, Φ p ∈ U → Φ p ∈ W.carrier →
      Function.Surjective (fderiv ℝ (g ∘ Φ) p))
    (hproper : ∀ K ⊆ dom, IsCompact K →
      IsCompact ({p | p ∈ O ∧ Φ p ∈ W.carrier} ∩ K ×ˢ univ)) : LevelFamily Q' where
  dom := dom
  isOpen_dom' := hdom
  carrier := {p | p ∈ O ∧ Φ p ∈ W.carrier}
  proper' := hproper
  IsEquation U' g' := ∃ U g, W.IsEquation U g ∧ U' = O ∩ Φ ⁻¹' U ∧ g' = g ∘ Φ
  isEquation' := by
    rintro U' g' ⟨U, g, hg, rfl, rfl⟩
    obtain ⟨hU, hgs, hz, -⟩ := W.isEquation' U g hg
    exact ⟨hΦ.continuousOn.isOpen_inter_preimage hO hU,
      hgs.comp (hΦ.mono inter_subset_left) fun p hp => hp.2,
      fun p hp => ⟨fun h => (hz _ hp.2).1 h.2, fun h => ⟨hp.1, (hz _ hp.2).2 h⟩⟩,
      fun p hp => hsurj U g hg p hp.1.1 hp.1.2 hp.2.2⟩
  exists_equation' p hp hpd := by
    obtain ⟨U, g, hg, hU⟩ := W.exists_equation' _ hp.2 (hmaps p hp.1 hpd)
    exact ⟨_, _, ⟨U, g, hg, rfl, rfl⟩, hp.1, hU⟩
  compatible' := by
    rintro _ _ _ _ ⟨U, g, hg, rfl, rfl⟩ ⟨U', g', hg', rfl, rfl⟩ p hp hpU hpU' a b ha hb
    have hd : ∀ V f, W.IsEquation V f → Φ p ∈ V →
        ∀ v, fderiv ℝ (f ∘ Φ) p v = fderiv ℝ f (Φ p) (fderiv ℝ Φ p v) := by
      intro V f hf hV v
      obtain ⟨hVo, hfs, -, -⟩ := W.isEquation' V f hf
      rw [fderiv_comp p ((hfs.contDiffAt (hVo.mem_nhds hV)).differentiableAt (by simp))
        ((hΦ.contDiffAt (hO.mem_nhds hp.1)).differentiableAt (by simp))]
      rfl
    rw [hd U g hg hpU.2] at ha hb
    rw [hd U' g' hg' hpU'.2, hd U' g' hg' hpU'.2]
    exact W.compatible' U g U' g' hg hg' _ hp.2 hpU.2 hpU'.2 _ _ ha hb

variable {W : LevelFamily Q} {W' : LevelFamily Q'} {γ : ℝ → Q} {γ' : ℝ → Q'}

/-- The levels and co-orientations along two paths agree. -/
def AgreeAlong (W : LevelFamily Q) (γ : ℝ → Q) (W' : LevelFamily Q') (γ' : ℝ → Q') : Prop :=
  (∀ z, pathPoint γ' z ∈ W'.carrier ↔ pathPoint γ z ∈ W.carrier) ∧
    ∀ z, pathPoint γ z ∈ W.carrier → ∀ U g U' g', W.IsEquation U g → W'.IsEquation U' g' →
      pathPoint γ z ∈ U → pathPoint γ' z ∈ U' → ∀ a b,
        fderiv ℝ (g ∘ pathPoint γ) z a = (1, 0) → fderiv ℝ (g ∘ pathPoint γ) z b = (0, 1) →
          0 < pairDet (fderiv ℝ (g' ∘ pathPoint γ') z a) (fderiv ℝ (g' ∘ pathPoint γ') z b)

/-- **A path cobordism is one of every family with the same levels along a path.** -/
theorem IsPathCobordism.congr {L M : SpaceLink} {S : Knot.LinkCobordism L.2 M.2}
    (h : W.IsPathCobordism γ S) (hγ : W.IsTransversal γ) (hγ' : W'.IsTransversal γ')
    (hag : AgreeAlong W γ W' γ') : W'.IsPathCobordism γ' S := by
  obtain ⟨hcar, hor⟩ := hag
  have hS : S.carrier = {z | pathPoint γ' z ∈ W'.carrier} := by
    rw [h.1]
    exact Set.ext fun z => (hcar z).symm
  refine ⟨hS, fun V φ hφ r hr U' g' hg' hU' a' b' ha' hb' => ?_⟩
  have hz : pathPoint γ (φ r) ∈ W.carrier := (Set.ext_iff.1 h.1 _).1 (hφ.mapsTo hr)
  obtain ⟨U, g, hg, hU⟩ := W.exists_equation' _ hz (hγ.2.2.1 _)
  obtain ⟨a, ha⟩ := hγ.2.2.2 U g hg _ ⟨hU, hz⟩ (1, 0)
  obtain ⟨b, hb⟩ := hγ.2.2.2 U g hg _ ⟨hU, hz⟩ (0, 1)
  have ht := isTangentFrame_chart hγ'.1 (hS ▸ hφ) hr
  exact (frameDet_pos_iff (ht.1 U' g' hg' hU').1 (ht.1 U' g' hg' hU').2 ht.2 ha' hb'
    (hor _ hz U g U' g' hg hg' hU hU' a b ha hb)).2 (h.2 V φ hφ r hr U g hg hU a b ha hb)

/-- A path that a map of families carries to another agrees with it. -/
theorem agreeAlong_comap {O : Set (Q' × R3)} {hO : IsOpen O} {Φ : Q' × R3 → Q × R3}
    {hΦ : ContDiffOn ℝ ∞ Φ O} {dom : Set Q'} {hdom : IsOpen dom}
    {hmaps : ∀ p ∈ O, p.1 ∈ dom → (Φ p).1 ∈ W.dom}
    {hsurj : ∀ U g, W.IsEquation U g → ∀ p ∈ O, Φ p ∈ U → Φ p ∈ W.carrier →
      Function.Surjective (fderiv ℝ (g ∘ Φ) p)}
    {hproper : ∀ K ⊆ dom, IsCompact K →
      IsCompact ({p | p ∈ O ∧ Φ p ∈ W.carrier} ∩ K ×ˢ univ)}
    (hγ : ContDiff ℝ ∞ γ) (hγ' : ContDiff ℝ ∞ γ')
    (hin : ∀ z, pathPoint γ z ∈ W.carrier → pathPoint γ' z ∈ O)
    (heq : ∀ z, pathPoint γ' z ∈ O → Φ (pathPoint γ' z) = pathPoint γ z) :
    AgreeAlong W γ (comap W O hO Φ hΦ dom hdom hmaps hsurj hproper) γ' := by
  refine ⟨fun z => ⟨fun h => heq z h.1 ▸ h.2, fun h => ⟨hin z h, (heq z (hin z h)).symm ▸ h⟩⟩, ?_⟩
  rintro z hz U g _ _ hg ⟨U₁, g₁, hg₁, rfl, rfl⟩ hU hU' a b ha hb
  have hU₁ : pathPoint γ z ∈ U₁ := heq z hU'.1 ▸ hU'.2
  have hev : (g₁ ∘ Φ) ∘ pathPoint γ' =ᶠ[𝓝 z] g₁ ∘ pathPoint γ :=
    eventually_of_mem ((hO.preimage (contDiff_pathPoint hγ').continuous).mem_nhds hU'.1)
      fun y hy => congrArg g₁ (heq y hy)
  rw [hev.fderiv_eq, fderiv_comp_pathPoint hγ hg₁ hU₁, fderiv_comp_pathPoint hγ hg₁ hU₁]
  rw [fderiv_comp_pathPoint hγ hg hU] at ha hb
  exact W.compatible' U g U₁ g₁ hg hg₁ _ hz hU hU₁ _ _ ha hb

end Lasagna.GlTwo.LevelFamily

end
