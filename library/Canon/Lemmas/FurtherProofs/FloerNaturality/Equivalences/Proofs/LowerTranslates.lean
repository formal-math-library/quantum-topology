/-
Changes of the lower circles to a small translate are homotopy equivalences.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.TranslateMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.Relabelled

/-!
# Changes of the lower circles to a small translate

The triangles of three families of circles are those of the families in the cyclic order.  So the
triangles with a top generator of two lower families, one a small translate of the other, count the
transposes of bijective maps for some regular paths, which are bijective as well, and give homotopy
equivalences for all.

## Main results

* `FurtherProofs.FloerNaturality.IsDiscSetting.swap`: settings of a pair in the other order.
* `FurtherProofs.FloerNaturality.hasInverseAt_lower_of_isWaveTranslate`: lower circles.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerAnalysis.FlavourLevels
open FurtherTheory.FloerNaturality.Associativity (triangles)
open FloerTheory.TriangleEdges (cornerSum)
open FloerAnalysis.Isotopy (topPoint)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- Antichains of domains for a pair of families are some for the pair in the other order. -/
theorem IsDiscSetting.swap {f : Flavour} {hij : i ≠ j} {S : Set (D.Generator i j)}
    (h : IsDiscSetting (D.pair i j hij) f S) :
    IsDiscSetting (D.pair j i hij.symm) f (swapGenerator ⁻¹' S : Set (D.Generator j i)) := by
  have hoff : offCurves (range ∘ D.curve i) (range ∘ D.curve j) =
      offCurves (range ∘ D.curve j) (range ∘ D.curve i) := congrArg compl (union_comm _ _)
  have hμ : ∀ {x y : D.Generator j i}
      (φ : WhitneyClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) x.1 y.1) {μ : ℤ},
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve i) φ μ →
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) (Duality.classEquiv φ) μ :=
    fun φ _ => (isMaslovIndex_classEquiv_iff (D := D.pair j i hij.symm) φ _).2
  have hd : ∀ {x y : D.Generator j i}
      (φ : WhitneyClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) x.1 y.1)
      {g : D.Surface → ℤ}, IsDomain (range ∘ D.curve j) (range ∘ D.curve i) φ g →
        IsDomain (range ∘ D.curve i) (range ∘ D.curve j) (Duality.classEquiv φ) g :=
    fun φ _ hg p hp k =>
      (Duality.hasClassMultiplicity_classEquiv_iff φ k).trans (hg p (hoff ▸ hp) k)
  refine ⟨isClassClosed_swap hij h.closed, ?_, fun hf => ?_⟩
  · intro x hx y hy φ φ' g g' μ h₁ h₂ h₃ h₄ hw hle
    exact hoff ▸ h.antichain (swapGenerator y) hy (swapGenerator x) hx _ _ g g' μ (hμ φ h₁)
      (hμ φ' h₂) (hd φ h₃) (hd φ' h₄) hw (hoff ▸ hle)
  · intro x hx y hy φ φ' g g' μ h₁ h₂ h₃ h₄ hle
    exact hoff ▸ h.strong hf (swapGenerator y) hy (swapGenerator x) hx _ _ g g' μ (hμ φ h₁)
      (hμ φ' h₂) (hd φ h₃) (hd φ' h₄) (hoff ▸ hle)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {m : Fin D.k} {f : Flavour} {hij : i ≠ j}
  {hjl : j ≠ l} {hil : i ≠ l} {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}

/-- The reversed path of a regular one is regular for the families in the other order. -/
theorem isRegularPath_reverse {P : D.PathOn} (h : Δ.IsRegularPath 3 i j hij P) :
    Δ.IsRegularPath 3 j i hij.symm fun s => P (1 - s) where
  path := isNearlySymmetricPathFor_reverse Δ h.path
  regular := h.regular_reverse
  regular_reverse := by
    have e : (FloerAnalysis.Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) fun s => P (1 - s)) = P :=
      funext fun s => congrArg P (sub_sub_cancel 1 s)
    rw [e]
    exact h.regular

/-- **Changes of the lower circles to a small translate** are homotopy equivalences. -/
theorem hasInverseAt_lower_of_isWaveTranslate (W : IsWaveTranslate D G v v' l i j)
    {θ : D.Generator i j} (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v'))
    {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    (hSS : MatchesAlong θ (swapGenerator ⁻¹' S₃ : Set (D.Generator l i))
      (swapGenerator ⁻¹' S₂ : Set (D.Generator l j)))
    (H : IsProductSetting D m .minus f f (torsionGenerators D m i j) S₂ S₃) {Q R : D.PathOn}
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hij Q R φ) : HasInverseAt m Q R φ := by
  obtain ⟨P₀, Q₀, R₀, K, hP₀, hQ₀, hR₀, hK, -, hb, -⟩ :=
    exists_bijective_of_isWaveTranslate W hθ hSS Δ m hij hjl.symm H.one H.top.swap
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have htop := isTopGenerator_single_of_isWaveTranslate Δ hij W H.one hQ₀ hθ m
  have hQ₁ := isRegularPath_reverse hR₀
  have hR₁ := isRegularPath_reverse hP₀
  obtain ⟨J, hJ⟩ : ∃ J, J = trianglePaths (D := D) i l Q₀ (fun s => R₀ (1 - s))
    fun s => P₀ (1 - s) := ⟨_, rfl⟩
  have e₁ : J i j = Q₀ := hJ ▸ trianglePaths_fst _ _ _ hjl
  have e₂ : J j l = fun s => R₀ (1 - s) := hJ ▸ trianglePaths_snd _ _ _ hij
  have e₃ : J i l = fun s => P₀ (1 - s) := hJ ▸ trianglePaths_top _ _ _
  have hset := H.isTriangleSetting (J := J) hp hp' (e₁ ▸ hQ₀) (e₂ ▸ hQ₁) (e₃ ▸ hR₁)
  have h₁ : IsTriangleCount Δ 3 m (turnPaths J l) (swapGenerator ⁻¹' S₃)
      (torsionGenerators D m i j) (swapGenerator ⁻¹' S₂) (triangles m K) :=
    (isTriangleCount_triangles hil.symm hij hK).congr_paths
      (by simp only [turnPaths_self, e₃, trianglePaths_fst _ _ _ hij, sub_sub_cancel])
      (by simp only [turnPaths_of_ne _ hil, e₁, trianglePaths_snd _ _ _ hil.symm])
      (by simp only [turnPaths_self, e₂, trianglePaths_top, sub_sub_cancel])
  obtain ⟨t₁, t₂, t₃⟩ := turnPaths_turnPaths_turnPaths J hij hjl hil
  have h₂ := ((h₁.turn hset.turn hp hp').turn hset.turn.turn hp hp').congr_paths t₁.symm t₂.symm
    t₃.symm
  have e : cornerSum (fun (y : S₂) (x : torsionGenerators D m i j) (v : S₃) =>
      triangles m K (swapGenerator v.1) x.1 (swapGenerator y.1))
      (torsionPart m (Finsupp.single (θ, ⟨0, mem_Iic.2 le_rfl⟩) 1)) =
      fun (y : S₂) (v : S₃) => triangles m K (swapGenerator v.1) θ (swapGenerator y.1) :=
    funext₃ fun y v n => by
      have := cornerSum_ofBlock (c := fun y x v => triangles m K (swapGenerator v) x
        (swapGenerator y)) (torsionPart m (Finsupp.single (θ, ⟨0, mem_Iic.2 le_rfl⟩) 1)) y.1 v.1 n
      rw [ofBlock_torsionPart hij htop] at this
      exact this.symm.trans ((Finsupp.sum_single_index (zero_mul _)).trans
        (by rw [one_mul, add_zero]))
  have h₀ : IsLowerMap Δ m f hij (fun s => R₀ (1 - s)) (fun s => P₀ (1 - s))
      (levelMap (fun (y : S₂) (v : S₃) => triangles m K (swapGenerator v.1) θ (swapGenerator y.1))
        f.levels) := ⟨Q₀, _, _, hQ₀, htop, hJ ▸ h₂, congrArg (levelMap · f.levels) e.symm⟩
  have hb' : Bijective (levelMap (fun (y : S₂) (v : S₃) =>
      triangles m K (swapGenerator v.1) θ (swapGenerator y.1)) f.levels) := by
    let σ : (swapGenerator ⁻¹' S₂ : Set (D.Generator l j)) ≃ S₂ :=
      swapGeneratorEquiv.subtypeEquiv fun _ => Iff.rfl
    let σ' : (swapGenerator ⁻¹' S₃ : Set (D.Generator l i)) ≃ S₃ :=
      swapGeneratorEquiv.subtypeEquiv fun _ => Iff.rfl
    have hc := levelMap_comp_lmapDomain (R := ZMod 2) σ σ'
      (c := fun v x => triangles m K x.1 θ v.1)
      (c' := fun y v => triangles m K (swapGenerator v.1) θ (swapGenerator y.1))
      (fun _ _ _ => rfl) f.levels
    refine (Bijective.of_comp_iff _ (bijective_relabel (R := ZMod 2) (L := f.levels) σ)).1 ?_
    rw [← LinearMap.coe_comp, hc]
    exact (bijective_relabel σ').comp hb
  obtain ⟨B, hB⟩ := exists_joining S₂ hQ hQ₁
  obtain ⟨C, hC⟩ := exists_joining S₃ hR₁ hR
  have h₃ := h₀.comp_comp_joining H hB hC
  have h₄ := h₃.areHomotopicAt H hQ hR hφ
  exact (HasHomotopyInverse.of_bijective h₄.1
    ((H.top.isEquivariantChainMap_joiningMap (m := m) H.one hC).2.comp
      (hb'.comp (H.snd.isEquivariantChainMap_joiningMap (m := m) H.one hB).2))).of_homotopic h₄

end FurtherProofs.FloerNaturality
