/-
Tautological moves between conjugate vertices.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.Paths
import Canon.Lemmas.HeegaardFloer.Conjugation.Relabel

/-!
# Conjugation carries tautological moves to tautological moves

A diffeomorphism that carries one diagram with its path to another carries a conjugate of the
first to every conjugate of the second: the identification of their surfaces is the given
biholomorphism between two antiholomorphic maps.  So the conjugate of a tautological move is the
tautological move of the same diffeomorphism, and its map is the given one seen through `η`.

## Main results

* `FloerAnalysis.IsTransport.conjugate`: transports between conjugate vertices.
* `FloerAnalysis.exists_chainMove_tautological`: equivariance for tautological moves.
-/

open scoped Manifold ContDiff
open HeegaardFloer

noncomputable section

namespace HeegaardFloer.IsAntiholomorphic

variable {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [TopologicalSpace S'']
  [ChartedSpace ℂ S''] {h : S → S'} {k : S' → S''}

/-- A holomorphic map followed by an antiholomorphic one is antiholomorphic. -/
theorem comp_mdifferentiable (hk : IsAntiholomorphic k) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) :
    IsAntiholomorphic (k ∘ h) := by
  refine ⟨hk.1.comp (ModuliTransport.contMDiff_real
    (FloerAnalysis.Transport.contMDiff_omega hh)), fun p v => ?_⟩
  have hd := Conjugation.hasMFDerivAt_real (hh p)
  rw [mfderiv_comp p (hk.1.mdifferentiableAt (by simp)) hd.mdifferentiableAt, hd.mfderiv]
  set A : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) h p
  have key := hk.2 (h p) (A v)
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul] at key
  exact key

end HeegaardFloer.IsAntiholomorphic

namespace FloerAnalysis

section Surfaces

variable {S S' T T' : Type*} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace T]
  [TopologicalSpace T']

/-- The identification of the surfaces of two conjugate pairs induced by an identification of the
pairs. -/
abbrev conjugateSurfaceMap (h : S ≃ₜ T) (a : S ≃ₜ S') (b : T ≃ₜ T') : S' ≃ₜ T' :=
  a.symm.trans (h.trans b)

/-- What the identification of two pairs carries, that of their conjugates carries. -/
theorem carries_conjugateSurfaceMap_iff {h : S ≃ₜ T} {a : S ≃ₜ S'} {b : T ≃ₜ T'}
    {d₁ d₂ d₁' d₂' : ℕ} {x : SymmetricProductSpace S d₁} {y : SymmetricProductSpace T d₂}
    {x' : SymmetricProductSpace S' d₁'} {y' : SymmetricProductSpace T' d₂'} (hx : Carries a x x')
    (hy : Carries b y y') :
    Carries (conjugateSurfaceMap h a b) x' y' ↔ Carries h x y := by
  refine ⟨fun hxy => ?_, fun hxy => (hx.symm.comp hxy).comp hy⟩
  have e : (b.symm ∘ (conjugateSurfaceMap h a b) ∘ a : _ → _) = h := funext fun q => by simp
  exact e ▸ (hx.comp hxy).comp hy.symm

end Surfaces

variable {X X' : BasedThreeManifold}

/-- The conjugates of a diagram and of its image are image diagrams. -/
theorem IsImageDiagram.conjugate {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier}
    {D D₁ : AnalyticDiagram X.orientation} {E E₁ : AnalyticDiagram X'.orientation}
    {h : D.Surface ≃ₜ E.Surface} {a : D.Surface ≃ₜ D₁.Surface} {b : E.Surface ≃ₜ E₁.Surface}
    (hd : IsImageDiagram d D E h) (ha : IsConjugateDiagram D D₁ a)
    (hb : IsConjugateDiagram E E₁ b) :
    IsImageDiagram d D₁ E₁ (conjugateSurfaceMap h a b) := by
  obtain ⟨g₁, l₁, u₁, c₁, a₁, b₁, z₁⟩ := hd
  obtain ⟨g₂, l₂, u₂, c₂, -, a₂, b₂, z₂⟩ := ha
  obtain ⟨g₃, l₃, u₃, c₃, -, a₃, b₃, z₃⟩ := hb
  have ea : ∀ q, a (a.symm q) = q := a.apply_symm_apply
  refine ⟨g₃.trans (g₁.trans g₂.symm), by rw [l₂, u₁, l₃], by rw [u₂, l₁, u₃], funext fun q => ?_,
    ?_, ?_, ?_⟩
  · exact (congrFun c₃ (h (a.symm q))).trans ((congrFun c₁ (a.symm q)).trans
      (congrArg d ((congrFun c₂ (a.symm q)).symm.trans (congrArg D₁.inclusion (ea q)))))
  · refine ((Set.range_comp (fun A => d '' A) _).trans ?_).trans a₃.symm
    rw [a₂, ← Set.range_comp]
    exact b₁
  · refine ((Set.range_comp (fun A => d '' A) _).trans ?_).trans b₃.symm
    rw [b₂, ← Set.range_comp]
    exact a₁
  · exact (congrArg (fun q => b (h q)) ((congrArg a.symm z₂.symm).trans
      (a.symm_apply_apply _))).trans ((congrArg b z₁).trans z₃)

variable {f : Flavour} {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {t t' : Manifold.VectorFieldClass (𝓡 3) X'.carrier} 
   {n : FloerVertex X f s} {n' : FloerVertex X f s'}
  {m : FloerVertex X' f t} {m' : FloerVertex X' f t'}
  {h : n.diagram.Surface ≃ₜ m.diagram.Surface} {a : n.diagram.Surface ≃ₜ n'.diagram.Surface}
  {b : m.diagram.Surface ≃ₜ m'.diagram.Surface}

/-- **Transports between conjugate vertices.**  A diffeomorphism that transports a vertex to
another transports every conjugate of the first to every conjugate of the second. -/
theorem IsTransport.conjugate {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier}
    (hd : IsTransport d n.diagram n.path m.diagram m.path h) (ha : n.IsConjugate n' a)
    (hb : m.IsConjugate m' b) :
    IsTransport d n'.diagram n'.path m'.diagram m'.path (conjugateSurfaceMap h a b) := by
  refine ⟨hd.1.conjugate ha.1 hb.1,
    (hb.1.2.2.2.2.1.comp_mdifferentiable hd.2.1).mdifferentiable_comp ha.1.isAntiholomorphic_symm,
    (ha.1.2.2.2.2.1.comp_mdifferentiable hd.2.2.1).mdifferentiable_comp
      hb.1.isAntiholomorphic_symm, ?_⟩
  obtain ⟨A, hA, -⟩ := ha.symm.exists_diffeomorph
  obtain ⟨B, hB, -⟩ := hb.exists_diffeomorph
  obtain ⟨F, hF⟩ := exists_diffeomorph_carries_of_mdifferentiable (n := n.diagram.genus + 1 - 1)
    (n' := m.diagram.genus + 1 - 1) hd.2.1 hd.2.2.1 (by rw [hd.1.1])
  have h₁ := ha.symm.2.comp hd.2.2.2.reverse ⟨A, hA⟩ ⟨F, hF⟩
  have h₂ := h₁.comp hb.2.reverse ⟨A.trans F, fun x => (hA x).comp (hF _)⟩ ⟨B, hB⟩
  simp only [neg_neg, sub_sub_cancel] at h₂
  exact h₂

variable  {μn μm μn' μm' : FloerVertex X f s}

/-- **Conjugation carries tautological moves to tautological moves.** -/
theorem exists_chainMove_tautological (hs : SmoothEulerStructure.conj s = s)
    {a : μn.diagram.Surface ≃ₜ μn'.diagram.Surface} {b : μm.diagram.Surface ≃ₜ μm'.diagram.Surface}
    (ha : μn.IsConjugate μn' a) (hb : μm.IsConjugate μm' b) {d : BasedDiffeomorphism X X}
    (hd : d.IsIsotopicToId) (ht : μn.IsImage d μm) {φ : μn.Chains →ₗ[ZMod 2] μm.Chains}
    (hφ : (ElementaryMove.tautological μn μm d hd ht).IsChainMap φ) :
    ∃ ψ, IsChainMoveComposite μn' μm' ψ ∧
      μn.AreHomotopic μm' (ψ ∘ₗ μn.conjugationIso μn' a) (μm.conjugationIso μm' b ∘ₗ φ) := by
  obtain ⟨h, hh, hφ⟩ := hφ
  have key := ha.homotopic_levelMap (c' := pointCoefficient fun x' y' =>
    Carries (conjugateSurfaceMap h a b) x'.1.1 y'.1.1) hb hs hs hs hs
    (fun x y x' y' hx hy i => by
      classical exact if_congr (and_congr_right' (carries_conjugateSurfaceMap_iff hx hy)) rfl rfl) hφ
  exact ⟨_, .move (.tautological μn' μm' d hd ⟨_, hh.conjugate ha hb⟩) _
    ⟨_, hh.conjugate ha hb, key.1⟩, key.2⟩

end FloerAnalysis
