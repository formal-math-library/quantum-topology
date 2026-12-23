/-
Systems of orientations and signed counts of a diagram and of its image under a diffeomorphism.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.LocalStep
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.PlacedTransport

/-!
# Signed counts on the image of a diagram

Let a diffeomorphism of the surface of a pointed diagram come with one of the symmetric products
that pulls the paths of some data of the image back to tamed paths.  If the pullback of one of these
paths has the signed counts of another path, then the diagram and its image have the same signs at
these paths.

## Main results

* `FurtherProofs.ContactClass.haveSameSigns_pushforward`: both directions.
* `FurtherProofs.ContactClass.haveSameSigns_of_isTrivialisedFamily`: nearby surfaces.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Degeneration FloerAnalysis.SymFamily
open FloerAnalysis.Orientation (HasSignRatio IsTamedPath)

noncomputable section

namespace FurtherProofs.ContactClass

variable {D : PointedDiagram}

/-- Systems whose ratio over every class is one have the same signed counts. -/
theorem pointedCount_eq_of_hasSignRatio_one {o o' : TamedOrientations D}
    (h : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
      HasSignRatio (x := x) (y := y) o o' φ 1) (m : Fin D.k)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x y : D.Generator) (n : ℤ) : pointedCount o' m J x y n = pointedCount o m J x y n :=
  congrArg (fun w => AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
    (range ∘ D.lower) (range ∘ D.upper) (D.w m) J x.1 y.1 w n) (funext₂ fun φ O => by
      simp [FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio (h x y φ) J O])

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
  {h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T} {hh : IsOrientationPreservingOn h univ}
  {Φ : SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace T D.d}
  {Y : Type} [TopologicalSpace Y] {lb ub : Set Y} {g : D.Surface → Y} {g' : T → Y}
  {S : Set D.Generator} {S' : Set (D.pushforward h hh).Generator}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace T D.d)}

/-- **The image of a diagram has the same signs**, if the pullback of the path has the signed counts
of the other path in every class of index one. -/
theorem haveSameSigns_pushforward
    (hA : ∀ s ∈ torus (range ∘ D.lower), Φ s = symmetricHomeomorph h s)
    (hB : ∀ s ∈ torus (range ∘ D.upper), Φ s = symmetricHomeomorph h s)
    (hΦ : ∀ (x y : D.Generator)
      (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y u →
        ((Φ.toHomeomorph : C(_, _)).comp u).HomotopicWith
          ((symmetricMap h).comp u)
          (IsWhitneyDisk (torus (range ∘ (D.pushforward h hh).lower))
            (torus (range ∘ (D.pushforward h hh).upper))
            (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1)))
    (A' : AnalyticData (D.pushforward h hh))
    (hP : ∀ K, A'.IsPath K → IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (pullbackPath Φ K)) (hK : A'.IsPath K) (hk : D.k = 1) (hg : ∀ p, g' (h p) = g p)
    (hS : ∀ x, x ∈ S ↔ D.pushGenerator h hh x ∈ S')
    (hfin : ∀ x ∈ S, ∀ y ∈ S, ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (Orbits (D.pushforward h hh).lower (D.pushforward h hh).upper
        (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) K
        (D.pushClass h hh x.1 y.1 φ)).Finite)
    (hsum : ∀ x ∈ S, ∀ y ∈ S, ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (Orbits D.lower D.upper (pullbackPath Φ K) φ).Finite → ∀ õ : TamedOrientations D,
        ∑ᶠ O ∈ Orbits D.lower D.upper (pullbackPath Φ K) φ,
            õ.diskSign (x := x) (y := y) (pullbackPath Φ K) φ O =
          ∑ᶠ O ∈ Orbits D.lower D.upper J φ, õ.diskSign (x := x) (y := y) J φ O) :
    HaveSameSigns (⟨D, lb, ub, g, S⟩ : PlacedSet Y) ⟨D.pushforward h hh, lb, ub, g', S'⟩ J K
        (fun x : S => x.1) (fun x => D.pushGenerator h hh x.1) ∧
      HaveSameSigns (⟨D.pushforward h hh, lb, ub, g', S'⟩ : PlacedSet Y) ⟨D, lb, ub, g, S⟩ K J
        (fun x : S => D.pushGenerator h hh x.1) fun x => x.1 := by
  classical
  obtain ⟨μ, hμr, -, hμc⟩ := exists_pushedTamed (D := D) (h := h) (hh := hh) hA hB hΦ A' hP
  obtain ⟨ν, hνr, hμν⟩ := exists_backward_of_hasSignRatio hμr
  have hcount : ∀ õ (x y : S) m m' n, pointedCount (D := D.pushforward h hh) (μ õ) m' K
      (D.pushGenerator h hh x.1) (D.pushGenerator h hh y.1) n = pointedCount õ m J x.1 y.1 n := by
    intro õ x y m m' n
    have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
    obtain rfl := Subsingleton.elim m m'
    unfold pointedCount AnalyticDiagram.integralHomology.count
    split_ifs with hn
    · rfl
    refine (finsum_comp_equiv (D.pushClass h hh x.1.1 y.1.1)).symm.trans (finsum_congr fun φ => ?_)
    have hiff : AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk
          (range ∘ (D.pushforward h hh).lower) (range ∘ (D.pushforward h hh).upper)
          ((D.pushforward h hh).w m) (D.pushClass h hh x.1.1 y.1.1 φ) n ↔
        AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) (D.w m) φ n :=
      and_congr (forall_congr' fun μ => iff_congr (D.isMaslovIndex_pushClass_iff h hh x.1 y.1 φ μ)
        Iff.rfl) (forall_congr' fun k => iff_congr
          (D.isClassMultiplicity_pushClass_iff h hh x.1.1 y.1.1 φ (D.w m) k) Iff.rfl)
    by_cases hφ : AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n
    swap
    · exact (if_neg fun h => hφ (hiff.1 h)).trans (if_neg hφ).symm
    have hμ1 := (hφ.1 1).2 rfl
    obtain ⟨hf, heq⟩ := hμc K hK õ x.1 y.1 φ
    exact (if_pos (hiff.2 hφ)).trans ((heq.trans (hsum x.1 x.2 y.1 y.2 φ hμ1
      (hf (hfin x.1 x.2 y.1 y.2 φ hμ1)) õ)).trans (if_pos hφ).symm)
  have hdiff := fun (õ õ' : TamedOrientations D) (o o' : TamedOrientations (D.pushforward h hh))
      (δ : C(Y, Circle) →* ℤˣ) =>
    hasTamedDifference_pushforward_iff (D := D) (T := T) (h := h) (hh := hh) (lb := lb) (ub := ub)
      hg hS (õ := õ) (õ' := õ') (o := o) (o' := o') (δ := δ)
  refine ⟨⟨μ, fun õ õ' δ hd => (hdiff õ õ' (μ õ) (μ õ') δ fun x y φ ε => ?_).1 hd, hcount⟩,
    ⟨ν, fun o o' δ hd => (hdiff (ν o) (ν o') o o' δ fun x y φ ε => ?_).2 hd,
      fun o x y m m' n => ?_⟩⟩
  · refine ⟨hμr õ õ' x y φ ε, fun h => ?_⟩
    obtain ⟨a, ha⟩ := exists_hasSignRatio_tamed õ õ' (x := x) (y := y) φ
    rwa [SignedStages.hasSignRatio_tamed_unique h (hμr õ õ' x y φ a ha)]
  · refine ⟨fun h => ?_, hνr o o' x y φ ε⟩
    obtain ⟨a, ha⟩ := exists_hasSignRatio_tamed o o' (x := D.pushGenerator _ hh x)
      (y := D.pushGenerator _ hh y) (D.pushClass _ hh x.1 y.1 φ)
    rwa [SignedStages.hasSignRatio_tamed_unique h (hνr o o' x y φ a ha)]
  · exact (hcount (ν o) x y m' m n).symm.trans (pointedCount_eq_of_hasSignRatio_one (hμν o) m K _ _
      n).symm

section Family

variable {A : AnalyticData D} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)] {σ : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Ψ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {m : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {a₀ a : E} {W : Set (SymmetricProductSpace D.Surface D.d)}
  {L : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (R a) D.d)} {ι : R a → Y}

/-- **Nearby surfaces have the same signs**: a diagram and its image on another surface of a
trivialised family, if the pullback of the path has the signed counts of the other path. -/
theorem haveSameSigns_of_isTrivialisedFamily
    (hF : IsTrivialisedFamily σ Ψ A.metric m univ a₀ W) (hWV : W ⊆ A.nearDiagonal)
    (hσ : IsOrientationPreservingOn (σ a) univ) (A' : AnalyticData (D.pushforward (σ a) hσ))
    (hP : ∀ K, A'.IsPath K → IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (pullbackPath (Ψ a) K)) (hL : A'.IsPath L) (hk : D.k = 1) (hg : ∀ p, ι (σ a p) = g p)
    (hfin : ∀ x ∈ S, ∀ y ∈ S, ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (Orbits (D.pushforward (σ a) hσ).lower (D.pushforward (σ a) hσ).upper
        (x := D.pushGenerator (σ a) hσ x) (y := D.pushGenerator (σ a) hσ y) L
        (D.pushClass (σ a) hσ x.1 y.1 φ)).Finite)
    (hsum : ∀ x ∈ S, ∀ y ∈ S, ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (Orbits D.lower D.upper (pullbackPath (Ψ a) L) φ).Finite → ∀ õ : TamedOrientations D,
        ∑ᶠ O ∈ Orbits D.lower D.upper (pullbackPath (Ψ a) L) φ,
            õ.diskSign (x := x) (y := y) (pullbackPath (Ψ a) L) φ O =
          ∑ᶠ O ∈ Orbits D.lower D.upper J φ, õ.diskSign (x := x) (y := y) J φ O) :
    HaveSameSigns (⟨D, lb, ub, g, S⟩ : PlacedSet Y)
        ⟨D.pushforward (σ a) hσ, lb, ub, ι, D.pushGenerator (σ a) hσ '' S⟩ J L
        (fun x : S => x.1) (fun x => D.pushGenerator (σ a) hσ x.1) ∧
      HaveSameSigns
        (⟨D.pushforward (σ a) hσ, lb, ub, ι, D.pushGenerator (σ a) hσ '' S⟩ : PlacedSet Y)
        ⟨D, lb, ub, g, S⟩ L J (fun x : S => D.pushGenerator (σ a) hσ x.1) fun x => x.1 := by
  have hball : a ∈ Metric.ball a₀ (dist a a₀ + 1) := Metric.mem_ball.2 (lt_add_one _)
  have hoff : ∀ z ∉ W, Ψ a z = symmetricHomeomorph (d := D.d) (σ a) z := fun z hz => by
    obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective z
    exact (hF.apply_of_notMem _ (mem_univ a) q hz).trans (symmetricMap_mk _ q).symm
  have hlW : Disjoint (torus (range ∘ D.lower)) W := disjoint_left.2 fun s hs hsW =>
    disjoint_left.1 A.disjoint_closure (subset_closure (hWV hsW)) (Or.inl hs)
  have huW : Disjoint (torus (range ∘ D.upper)) W := disjoint_left.2 fun s hs hsW =>
    disjoint_left.1 A.disjoint_closure (subset_closure (hWV hsW)) (Or.inr hs)
  refine haveSameSigns_pushforward (fun s hs => hoff s (disjoint_left.1 hlW hs))
    (fun s hs => hoff s (disjoint_left.1 huW hs)) (fun x y u hu => ?_) A' hP hL hk hg
    (fun x => (Equiv.injective _).mem_set_image.symm) hfin hsum
  obtain ⟨w, hwc, -, hhom⟩ :=
    hF.exists_homotopicWith_comparisonMap (subset_univ _) hball hlW huW hu
  have h1 : ((Ψ a).toHomeomorph : C(_, _)).comp u = (symmetricMap (σ a)).comp w :=
    ContinuousMap.ext fun z => by
      show Ψ a (u z) = SymmetricProductSpace.map (σ a) (w z)
      rw [hwc z, map_comparisonMap]
  rw [h1]
  exact MaslovTransport.homotopicWith_comp (symmetricMap (σ a)) (D.mapsTo_push (σ a) D.lower)
    (D.mapsTo_push (σ a) D.upper) rfl rfl hhom.symm

end Family

end FurtherProofs.ContactClass

end
