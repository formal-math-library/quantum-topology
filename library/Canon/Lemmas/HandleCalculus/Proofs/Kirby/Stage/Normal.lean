/-
The normal form of a reading over the column level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Lift
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Isotopy
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Column
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Unlink
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Manifold.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FirstBetti
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Presented

/-!
# Readings over the column level

The dots of a reading are an unlink with framings zero, so they are isotopic to the round circles
over the rows.  The surgered manifolds then correspond, the tubes of the node are carried to the
column level, and the diagram read there is related to the reading by moves.  The number of rows
is the first Betti number of the level.

## Main results

* `HandleCalculus.Calculus.exists_normal_reading`
* `HandleCalculus.Calculus.rowCount_unique`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M} {N : Cerf.Node M}

/-- When a diffeomorphism of surgered manifolds is a map of space off the links, its differential
reads as the one of that map. -/
private theorem tangentMap_gluing_comm {Y Y' : ClosedOrientedManifold 3} {F F' : SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
    {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}
    {τ' : Fin F'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → Y'.carrier}
    {σ' : Fin F'.numComponents → ℝ × ℂ → Y'.carrier}
    (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (g' : F'.toLink.IsSurgeryGluing Y'.orientation τ' ψ' σ')
    (f : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier) {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ)
    (hfψ : ∀ p ∉ F.toLink.image, f (ψ (toSphereThree p)) = ψ' (toSphereThree (φ p)))
    {x : E3} (hx : x ∉ F.toLink.image) (hx' : φ x ∉ F'.toLink.image) (v : E3) :
    tangentMap (𝓡 3) (𝓡 3) f (tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        (⟨x, v⟩ : TangentBundle (𝓡 3) E3)) =
      tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree)
        (⟨φ x, fderiv ℝ φ x v⟩ : TangentBundle (𝓡 3) E3) := by
  have hev : (f ∘ (ψ ∘ toSphereThree)) =ᶠ[𝓝 x] ((ψ' ∘ toSphereThree) ∘ φ) := by
    filter_upwards [F.toLink.isCompact_image.isClosed.isOpen_compl.mem_nhds hx] with p hp
    exact hfψ p hp
  have hχ := (isLocalDiffeomorphAt_gluing g hx).mdifferentiableAt (by simp)
  have hχ' := (isLocalDiffeomorphAt_gluing g' hx').mdifferentiableAt (by simp)
  have hφd : MDifferentiableAt (𝓡 3) (𝓡 3) φ x :=
    (hφ.differentiable (by simp) x).mdifferentiableAt
  rw [← tangentMap_comp_at (f := ψ ∘ toSphereThree) (g := f)
    (⟨x, v⟩ : TangentBundle (𝓡 3) E3) (f.contMDiff.mdifferentiableAt (by simp)) hχ]
  have he : (⟨φ x, fderiv ℝ φ x v⟩ : TangentBundle (𝓡 3) E3) =
      tangentMap (𝓡 3) (𝓡 3) φ (⟨x, v⟩ : TangentBundle (𝓡 3) E3) := by
    rw [tangentMap, mfderiv_eq_fderiv]
    rfl
  rw [he, ← tangentMap_comp_at (f := φ) (g := ψ' ∘ toSphereThree)
    (⟨x, v⟩ : TangentBundle (𝓡 3) E3) hχ' hφd]
  exact Bundle.TotalSpace.ext hev.self_of_nhds (heq_of_eq (by
    show mfderiv (𝓡 3) (𝓡 3) (f ∘ (ψ ∘ toSphereThree)) x _ = _
    rw [hev.mfderiv_eq]
    rfl))

namespace Calculus

variable {D : KirbyDiagram}

/-- **Normal form of readings**: a reading is related by moves to the diagram read by tubes in
the column level. -/
theorem exists_normal_reading (hN : N.IsRegular) (hD : IsReading N o D) :
    ∃ k, ∀ (Y : ClosedOrientedManifold 3) (j : Y.carrier → EuclideanSpace ℝ (Fin 4))
      (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
      (ψ : SphereThree → Y.carrier) (σ : Fin k → ℝ × ℂ → Y.carrier) (α β m : ℝ → ℝ)
      (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m),
      ∃ (J : Y.carrier → M) (T : Fin N.count → ℝ × ℂ → Y.carrier)
        (hT : IsReadable (roundFramedLink h.circles) ψ T)
        (hd : IsDottable (readPair h.gluing hT) (pairDots (isApart_readLink h.gluing hT))),
        IsLevelCopy N o Y J ∧ Cerf.IsTubes T ∧ (∀ i p, J (T i p) = N.tube i p) ∧
          KirbyDiagram.MoveEquivalent D
            (spatialDiagram (readPair h.gluing hT) (pairDots (isApart_readLink h.gluing hT))
              hd) := by
  obtain ⟨Y₀, j₀, T₀, F, G, e, hFG, b, q, hj₀, hT₀, ⟨-, τ, ψ₀, σ₀, hτ, g₀, hG⟩, hF, hm, hdot⟩ := hD
  refine ⟨F.numComponents, fun Y j A ψ σ α β m h => ?_⟩
  have hF₀ := framingNumber_eq_zero_of_linkingMatrix hF
  obtain ⟨hdp, hiso⟩ := exists_isIsotopic_pairDiagram hFG hF₀ hm hdot
  have hFd : ∃ Δ, IsSpanningDiscFamily (spatialLink F).toLink univ Δ := by
    obtain ⟨Δ, hΔ, hdis⟩ := hdp
    refine ⟨fun i => Δ (Fin.castAdd _ i), fun i _ => ?_, fun i _ l _ hil =>
      hdis _ i.isLt _ l.isLt fun e => hil (Fin.castAdd_injective _ _ e)⟩
    obtain ⟨h1, h2, h3, h4⟩ := hΔ (Fin.castAdd _ i) i.isLt
    refine ⟨h1, h2, h3, fun t => (h4 t).trans ?_⟩
    show Knot.stereoInv ((F.join G hFG).curve (Fin.castAdd _ i) _) = Knot.stereoInv (F.curve i _)
    rw [SpatialFramedLink.join_curve_left]
  obtain ⟨f, φ, Φ, eF, hf, -, hΦ, hcurve, -, hmem, hfψ⟩ :=
    SpatialFramedLink.exists_diffeomorph_eqOn_of_isSurgeryGluing
      (isIsotopic_roundFramedLink hF₀ hFd h.circles) hτ g₀ (hasTubeFramings_roundTube h.circles)
      h.gluing
  have hJ := hj₀.comp_symm f
    ((Manifold.Orientation.preserves_ofOther_iff Y₀.orientation Y.orientation f).2 hf)
  obtain ⟨T, hT, hJT⟩ := hJ.exists_tubeLift hN
  have hφ : ContDiff ℝ ∞ (φ.toFun 1) := φ.smooth.comp (contDiff_prodMk_right 1)
  have hoff : ∀ p ∉ F.toLink.image, φ.toFun 1 p ∉ (roundFramedLink h.circles).toLink.image :=
      fun p hp hm' =>
    hp (Canon.toSphereThree_injective.mem_set_image.1 ((hmem _).1 (hΦ p ▸ mem_image_of_mem _ hm' :
      Φ (toSphereThree p) ∈ (roundFramedLink h.circles).toLink.sphereImage)))
  have hGoff : ∀ i t, G.curve (e i) t ∉ F.toLink.image := fun i t hm' => by
    obtain ⟨a, s, he⟩ := mem_iUnion.1 hm'
    exact hFG a (e i) s t he
  have hband : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
      (⟨φ.toFun 1 (G.curve (e i) t),
        fderiv ℝ (φ.toFun 1) (G.curve (e i) t) (G.framing (e i) t)⟩ : TangentBundle (𝓡 3) E3) =
      coreBand T i t := fun i t => by
    rw [← tangentMap_gluing_comm g₀ h.gluing f hφ (fun p hp => (hfψ _ fun hm' =>
      hp (Canon.toSphereThree_injective.mem_set_image.1 hm')).trans (congrArg ψ (hΦ p)))
      (hGoff i t) (hoff _ (hGoff i t))]
    refine hJ.band_eq hT hJT ?_
    rw [← tangentMap_comp_at _ ((hj₀.1.comp f.symm.contMDiff).mdifferentiableAt (by simp))
      (f.contMDiff.mdifferentiableAt (by simp)),
      show (j₀ ∘ f.symm) ∘ f = j₀ from funext fun y => congrArg j₀ (f.symm_apply_apply y)]
    exact (congrArg (tangentMap (𝓡 3) (𝓡 4) j₀) (hG i t)).trans (hT₀ i t)
  have hr : IsReadable (roundFramedLink h.circles) ψ T := by
    refine ⟨hT.isCores, fun i s => ⟨_, hoff _ (hGoff i (s / (2 * Real.pi))),
      (congrArg Bundle.TotalSpace.proj (hband i (s / (2 * Real.pi)))).trans ?_⟩⟩
    show T i (2 * Real.pi * (s / (2 * Real.pi)), 0) = _
    rw [mul_div_cancel₀ s Real.two_pi_pos.ne']
  have hread : ∀ i t, (readLink h.gluing hr).curve i t = φ.toFun 1 (G.curve (e i) t) ∧
      (readLink h.gluing hr).framing i t =
        fderiv ℝ (φ.toFun 1) (G.curve (e i) t) (G.framing (e i) t) := fun i t => by
    have hx := hoff _ (hGoff i t)
    have h1 := (hband i t).trans (tangentMap_readLink h.gluing hr i t).symm
    have hp : φ.toFun 1 (G.curve (e i) t) = (readLink h.gluing hr).curve i t :=
      injOn_gluing h.gluing hx (spaceLift_mem (hr.mem i _)).1
        (congrArg Bundle.TotalSpace.proj h1)
    have h2 : tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        (⟨φ.toFun 1 (G.curve (e i) t),
          fderiv ℝ (φ.toFun 1) (G.curve (e i) t) (G.framing (e i) t)⟩ : TangentBundle (𝓡 3) E3) =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        (⟨φ.toFun 1 (G.curve (e i) t), (readLink h.gluing hr).framing i t⟩ :
          TangentBundle (𝓡 3) E3) :=
      h1.trans (congrArg _ (Bundle.TotalSpace.ext hp.symm HEq.rfl))
    exact ⟨hp.symm, (((isLocalDiffeomorphAt_gluing h.gluing hx).mfderivToContinuousLinearEquiv
      (by simp)).injective (eq_of_heq (Bundle.TotalSpace.mk.inj h2).2)).symm⟩
  have hnumG : ∀ l, (readLink h.gluing hr).framingNumber (e.symm l) = G.framingNumber l :=
    SpatialFramedLink.framingNumber_eq_of_isotopy (F := G) (G := readLink h.gluing hr) e.symm φ
      (fun _ => .id)
      (fun l t => by
        show φ.toFun 1 (G.curve l t) = (readLink h.gluing hr).curve (e.symm l) t
        rw [(hread (e.symm l) t).1, e.apply_symm_apply]) fun l => by
        have hv : (fun t => fderiv ℝ (φ.toFun 1) (G.curve l t) (G.framing l t)) =
            (readLink h.gluing hr).framing (e.symm l) :=
          funext fun t => by simpa using (hread (e.symm l) t).2.symm
        rw [hv]
        exact ((readLink h.gluing hr).isFraming (e.symm l)).homotopic_refl
  let p : Fin (F.numComponents + G.numComponents) ≃ Fin (F.numComponents + N.count) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr eF e.symm).trans finSumFinEquiv)
  have hpl : ∀ a, p (Fin.castAdd _ a) = Fin.castAdd _ (eF a) := fun a => by
    show finSumFinEquiv (Sum.map eF e.symm (finSumFinEquiv.symm (Fin.castAdd _ a))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  have hpr : ∀ a, p (Fin.natAdd _ a) = Fin.natAdd _ (e.symm a) := fun a => by
    show finSumFinEquiv (Sum.map eF e.symm (finSumFinEquiv.symm (Fin.natAdd _ a))) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl
  have hvia : (F.join G hFG).IsIsotopicVia (readPair h.gluing hr) p := by
    refine SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := F.join G hFG)
      (G := readPair h.gluing hr) p φ (fun _ => .id) (fun k t => ?_) fun k => ?_ <;>
    refine Fin.addCases (fun a => ?_) (fun a => ?_) k
    · exact ((congrArg (fun γ => φ.toFun 1 (γ t))
        (SpatialFramedLink.join_curve_left hFG a)).trans (hcurve a t)).trans
          ((congrFun (SpatialFramedLink.join_curve_left (isApart_readLink h.gluing hr) (eF a))
            t).symm.trans (congrArg (fun l => (readPair h.gluing hr).curve l t) (hpl a).symm))
    · exact ((congrArg (fun γ => φ.toFun 1 (γ t))
        (SpatialFramedLink.join_curve_right hFG a)).trans (by
          rw [(hread (e.symm a) t).1, e.apply_symm_apply] : _ = (readLink h.gluing hr).curve
            (e.symm a) t)).trans
          ((congrFun (SpatialFramedLink.join_curve_right (isApart_readLink h.gluing hr)
            (e.symm a)) t).symm.trans
              (congrArg (fun l => (readPair h.gluing hr).curve l t) (hpr a).symm))
    · exact (congrArg (readPair h.gluing hr).framingNumber (hpl a)).trans
        ((SpatialFramedLink.framingNumber_join_left (isApart_readLink h.gluing hr) (eF a)).trans
          ((framingNumber_roundFramedLink h.circles _).trans
            ((hF₀ a).symm.trans (SpatialFramedLink.framingNumber_join_left hFG a).symm)))
    · exact (congrArg (readPair h.gluing hr).framingNumber (hpr a)).trans
        ((SpatialFramedLink.framingNumber_join_right (isApart_readLink h.gluing hr)
          (e.symm a)).trans ((hnumG a).trans
            (SpatialFramedLink.framingNumber_join_right hFG a).symm))
  have hrel : AreMoveRelated (F.join G hFG) (pairDots hFG) (readPair h.gluing hr)
      (pairDots (isApart_readLink h.gluing hr)) := by
    refine areMoveRelated_of_isIsotopicVia hvia fun k => ?_
    obtain ⟨l, rfl⟩ := p.surjective k
    refine Iff.trans ?_ (iff_of_eq (congrArg (· ∈ pairDots hFG) (p.symm_apply_apply l).symm))
    induction l using Fin.addCases with
    | left a => rw [hpl]; exact iff_of_true (eF a).isLt a.isLt
    | right a =>
      rw [hpr]
      exact iff_of_false (fun hm => absurd hm (Nat.not_lt.2 (Nat.le_add_right _ _)))
        (fun hm => absurd hm (Nat.not_lt.2 (Nat.le_add_right _ _)))
  have hdot₀ : IsDottable (F.join G hFG) (pairDots hFG) :=
    ⟨(pairDiagram hFG hF₀ hdp).framing_dotted, hdp⟩
  exact ⟨_, T, hr, hrel.1.1 hdot₀, hJ, hT, fun i x => congrFun (congrFun hJT i) x,
    Relation.EqvGen.trans _ _ _ (.rel _ _ (Or.inl hiso)) (hrel.2 hdot₀ _)⟩

/-- The first Betti number of a column level is the number of rows. -/
private theorem toNat_bettiNumber_column {n : ℕ} {c : Fin n → ℂ} {Y : ClosedOrientedManifold 3}
    {j : Y.carrier → EuclideanSpace ℝ (Fin 4)}
    {A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)} {ψ : SphereThree → Y.carrier}
    {σ : Fin n → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ} {k : ℕ}
    (h : IsColumnLevel k c Y j A ψ σ α β m) : (Canon.bettiNumber ℚ 1 Y.carrier).toNat = n := by
  have hp : (roundFramedLink h.circles).IsSurgeryPresentation Y.orientation :=
    ⟨_, SpatialFramedLink.isIsotopicUnoriented_refl _, _, ψ, σ,
      hasTubeFramings_roundTube h.circles, h.gluing⟩
  have h1 := hp.toNat_bettiNumber_add_sigma
  rw [sigmaPos_add_sigmaNeg_eq_zero (linkingMatrix_roundFramedLink h.circles), add_zero] at h1
  exact h1

/-- Diffeomorphic column levels have equally many rows. -/
theorem rowCount_unique {k k' : ℕ} {Y Y' : ClosedOrientedManifold 3}
    {j : Y.carrier → EuclideanSpace ℝ (Fin 4)}
    {A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)} {ψ : SphereThree → Y.carrier}
    {σ : Fin k → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}
    (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m)
    {j' : Y'.carrier → EuclideanSpace ℝ (Fin 4)}
    {A' : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    {ψ' : SphereThree → Y'.carrier} {σ' : Fin k' → ℝ × ℂ → Y'.carrier} {α' β' m' : ℝ → ℝ}
    (h' : IsColumnLevel k' (rowCentre k') Y' j' A' ψ' σ' α' β' m')
    (θ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier) : k = k' := by
  rw [← toNat_bettiNumber_column h, ← toNat_bettiNumber_column h',
    Canon.bettiNumber_congr ℚ θ.toHomeomorph.toHomotopyEquiv 1]

end Calculus

end HandleCalculus

end
