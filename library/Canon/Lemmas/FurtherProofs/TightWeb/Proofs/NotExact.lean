/-
The instanton homology of the orbifolds which arise from a closed manifold and Hopf links.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TubeComposite
import Canon.Lemmas.FurtherProofs.InstantonKnot.Proofs.AllLaws
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkedCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.SeveralNecks
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Excision
import Canon.Lemmas.FurtherProofs.TightWeb.HopfSlice
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.SumCopies
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.SumPart

/-!
# Excision with several Hopf links

A closed manifold with non-zero instanton homology and copies of the three-sphere with a Hopf link
are cut along tori and glued crosswise.  The bordism which glues them and cuts them again is also
cut along three-tori, into the cylinders without tubes.  The cylinders over the spheres leave a
cycle of the three-torus at each neck, and the cylinder over the manifold sees these cycles.  So
no component of the result has zero instanton homology.

## Main result

* `FurtherProofs.TightWeb.IsHopfSum.not_isExact`
-/

open Set Function Topology Module
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.TightWeb

open Orbifold OrbifoldSpace
open FarTopology.Excision (torusAngles)
open InstantonKnot (IsLineOf officialNumbers)
open Manifold (FlatTorus)
open Manifold3 (realLine)

/-- **The new orbifold has instanton homology** in all components. -/
theorem IsHopfSum.not_isExact {ι Y Y' : Type}
    [OrbifoldSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    {T₀ : MetricFrame (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    {F₀ : QuaternionBundle T₀}
    {U₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} [TopologicalSpace Y]
    [OrbifoldSpace (𝓡 3) Y] {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T}
    {A : InstantonKnot.FloerSlice} {P : A.Space → Matrix (Fin 2) (Fin 2) ℂ}
    {U : ι → (Circle × Circle) × ℝ → A.Space} {a : A.Space → Y}
    {b : ι → OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Y}
    {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Circle × Circle) Y}
    [OrbifoldSpace ((𝓡 1).prod (𝓡 1)) (Σ _ : ι, Circle × Circle)]
    {TS : MetricFrame ((𝓡 1).prod (𝓡 1)) (Σ _ : ι, Circle × Circle) 2} {G : QuaternionBundle TS}
    [TopologicalSpace Y'] [OrbifoldSpace (𝓡 3) Y'] {T' : MetricFrame (𝓡 3) Y' 3}
    {F' : QuaternionBundle T'} {v : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Circle × Circle) Y'}
    {Ψ : Y ≃ Y'} [T2Space Y] [CompactSpace Y] [Finite ι] [Nonempty ι] (h₀ : IsHopfSphere F₀ U₀)
    (hd₀ : IsLocallyDouble (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hY : IsHopfSum F₀ A.marked.orientation P U F a b u) (hd : IsLocallyDouble (𝓡 3) Y)
    (hs : IsSharp (𝓡 3) Y) (hP : IsLineOf (𝓡 3) A.marked.curve P) (hU : ∀ i, IsOpenEmbedding (U i))
    (hU' : ∀ i, IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (U i))
    (ho : ∀ i, (Surface.torusOrientation.prod realLine).Preserves A.marked.orientation (U i))
    (hUd : Pairwise fun i l => Disjoint (range (U i)) (range (U l)))
    (hPU : ∀ i p, P (U i p) = torusLine p.1)
    (hA : ∀ p, p = 2 ∨ p = -2 → End.maxGenEigenspace A.orientation.muPoint p ≠ ⊥)
    (hΨ : Join.IsCrossing G F F' u v Ψ) {κ : Type} [Finite κ] {N' : κ → FloerSlice}
    {y' : ∀ k, (N' k).Space → Y'} {m' : ∀ k, (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h' : IsDivision N' F' y' m') (k : κ) : ¬ (N' k).IsExact := by
  classical
  intro hB
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have ρ (N : InstantonKnot.FloerSlice) : N.Retraction :=
    (officialNumbers.nonempty_retraction N).some
  -- the tori
  have hT : Surface.IsOfType (FlatTorus 2) 1 0 0 :=
    Surface.isOfType_torus.of_homeomorph torusAngles.symm.toHomeomorph
  obtain ⟨o, ho', -⟩ := Surface.torusOrientation.existsUnique_preserves (f := torusAngles)
    (torusAngles.contMDiff.of_le (by simp)) fun x =>
      (torusAngles.mfderivToContinuousLinearEquiv (by simp) x).bijective
  let c := torusAngles.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  have hc : (o.prod realLine).Preserves (Surface.torusOrientation.prod realLine) c :=
    ho'.prodMap (fun x => Manifold.Orientation.preservesAt_id realLine x)
      (torusAngles.contMDiff.mdifferentiable (by simp)) mdifferentiable_id
  have hu₀ (i) : IsOpenEmbedding (U i ∘ c) := (hU i).comp c.toHomeomorph.isOpenEmbedding
  have hodd (i) : Odd {s | (U i ∘ c) (s, 0) ∈ A.marked.curve}.ncard := by
    have h1 : {s | (U i ∘ c) (s, 0) ∈ A.marked.curve} = {torusAngles.symm 1} := ext fun s => by
      refine (hP.eq_zero_iff _).symm.trans ?_
      rw [comp_apply, hPU, isLineOf_torusLine.eq_zero_iff]
      exact torusAngles.toEquiv.eq_symm_apply.symm
    rw [h1, ncard_singleton]
    exact odd_one
  -- the closed bordism
  obtain ⟨K, q, e, θ, T₁, C₀, R₀, X₀, _, _, _, _, _, _, hq, he, hθ, hSθ, hK, hT₁, h₁, hX₀, hR₀,
    hR₀'⟩ := InstantonKnot.exists_tubesComposite (officialNumbers.values ρ)
      InstantonKnot.allLaws.toOperatorLaws o hT hu₀
      (fun i p => (c.isLocalDiffeomorph p).comp _ _ (hU' i _))
      (fun i p => (ho i _).comp (hc p) ((hU' i).mdifferentiable (by simp) _)
        (c.contMDiff.mdifferentiable (by simp) p))
      (fun i l hil => (hUd hil).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)) hP
      (p := fun s => torusLine (torusAngles s)) (fun i s x => hPU i (torusAngles s, x)) hodd
  -- its copy over orbifolds
  obtain ⟨N, φ, e₁, hN⟩ := FloerSlice.exists_isCopy A
  obtain ⟨L, φ', e₂, hL⟩ := FloerSlice.exists_isCopy K
  obtain ⟨R₁, Φ, hΦ, hRr, hin, hout, hcount⟩ := Bordism.exists_copy
    (φ := Sum.rec (fun _ => φ) fun _ => φ') (φ' := Sum.rec (fun _ => φ) fun k => k.elim)
    (e := familyEquiv e₁ e₂) (e' := singleEquiv e₁) (Sum.rec (fun _ => hN) fun _ => hL)
    (Sum.rec (fun _ => hN) fun k => k.elim) R₀
  obtain ⟨r₁, hr₁⟩ := Countable.exists_injective_nat (Unit ⊕ ι)
  obtain ⟨r₁', hr₁'⟩ := Countable.exists_injective_nat (Unit ⊕ Empty)
  obtain ⟨c₀, hc₀⟩ := officialNumbers.exists_isCount R₀ hr₁ hr₁'
  obtain ⟨c₁, hc₁, rfl⟩ := hcount hc₀
  -- the slices
  obtain ⟨H, a₁, m₁, p₁, q₁, χ, η, hH, hχ, hη, hχη⟩ := h₀.exists_floerSlice
  have hy := hY.isDivision hs hP hH hN
  have hk := hY.isRing hs (hΨ.agreesAlong true) (hΨ.isPair.source_eq true) hU' ho hPU hq ho' he hK
    hL
  -- the excision
  have i₀ : ι := Classical.arbitrary ι
  have : Nonempty (Σ _ : ι, Circle × Circle) := ⟨i₀, 1⟩
  have (N : FloerSlice) : Nonempty (SliceType.datum N).Slice := N.connectedSpace.toNonempty
  obtain ⟨V₂, Q, R, V₁, W, W', _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₂, h₃, hV, hQ, hR⟩ :=
    Join.exists_excision (N₁ := fun _ : ι => H) (N₂ := fun _ : Unit => N) hd.hasIndexStep hΨ hy h'
      hk (fun ⟨x, i, z⟩ => by
        obtain ⟨⟨_, w⟩, hw⟩ := hH.bijective.2 (hopfCollar (z, x))
        exact ⟨i, w, (congrArg (b i) hw).trans (hY.apply_false x i z).symm⟩)
      fun ⟨x, i, z⟩ => ⟨(), φ (U i (z, x)),
        (congrArg a (φ.symm_apply_apply _)).trans (hY.apply_true x i z).symm⟩
  obtain ⟨X, hX⟩ := FloerSlice.exists_isCylinder H
  obtain ⟨Z, L₁, C, _, _, _, _, _, _, _, _, h₄, hZ, hQ'⟩ := hY.exists_isCopies hd₀
    (hΨ.agreesAlong false) (hΨ.isPair.source_eq false) hH
    (k := fun x => (torusAngles (e (φ'.symm x)).1, (e (φ'.symm x)).2)) hk hQ hX
  obtain ⟨_, _, hR'⟩ := hY.exists_isIsomorphism hs hPU hu₀ (fun _ _ _ => rfl) hT₁ hR₀' hΦ hRr hin
    hout hR
  have hne {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} (X : Bordism N N') (i : ι) :
      Nonempty X.Space := ⟨X.incoming i (-1, (Classical.arbitrary (N i).Space :))⟩
  have := hne W (.inl (.inr ()))
  have := hne W' (.inr k)
  have := hne Q (.inl i₀)
  have := hne L₁ (.inl ())
  have := hne R (.inl ())
  have := hne C (.inr ())
  obtain ⟨w, s, hw, hw', hns⟩ := exists_passages h₃ h₂ h₄ hQ' hV hZ hX hχ hη hχη hB
  obtain ⟨p₂, α, q₂, ψ, hα, hψ, hs⟩ := exists_isSeen InstantonKnot.allLaws ρ hθ hSθ h₁ hX₀ hA
    hN.isPlain hL.isPlain hc₁ (officialNumbers.isMatrix hc₀) hw hw'
  exact hns _ _ _ _ hα hψ ((hR'.isSeen_iff (p := Sum.elim (fun _ => p₂) fun _ => s)
    (q := fun _ => q₂) (Sum.rec (fun _ => hα) fun _ => hw)
    (Sum.rec (fun _ => hψ) fun k => k.elim)).1 hs)

end FurtherProofs.TightWeb
