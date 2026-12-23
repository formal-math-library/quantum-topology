/-
Surgery triangles which change the bundle over a surface times the circle.
-/
import Canon.Lemmas.FurtherTheory.NullMove.Existence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.TurnSurgery
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Law
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.PlainSurgery
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.AddedCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.FibreKnot
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.InfiniteOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.NewCoreTube
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Split
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SurfaceCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ThirdSurgery
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Weights

/-!
# Surgery triangles for a surface times the circle

Let the bundle over a surface times the circle be even on the tori over the curves in the surface.
A knot in a fibre crosses the torus over some curve once.  Surgery on it makes the fibre simpler,
and two surgery triangles lead to the same product with a bundle which is odd on that torus.  The
surgeries lower the first Betti number.

## Main results

* `InstantonKnot.Marked.IsProductOf.exists_isTriangle`: the two triangles.
-/

open scoped Manifold ContDiff
open Set Function Metric Topology Knot Clasper InstantonFloer.Admissible FurtherTheory.NullMove

noncomputable section

namespace FurtherProofs.InstantonKnot.Marked

open PropertyP

/-- **Two surgery triangles change the bundle over a product.** -/
theorem IsProductOf.exists_isTriangle {A : Marked} {g : ℕ} (hg : 2 ≤ g) (hA : A.IsProductOf g)
    (hA' : ¬A.IsTwistedProduct g) (h1 : ∀ y, A.grading y = 1) :
    ∃ B C A' B' : Marked, A.IsTriangle B C ∧ C.IsTriangle A' B' ∧ A'.IsTwistedProduct g ∧
      B.HasSurface (g - 1) ∧ B'.HasSurface (g - 1) ∧ A.betti = B.betti + 1 ∧
        A'.betti = C.betti + 1 := by
  obtain ⟨hS, act, hact⟩ := hA
  obtain ⟨S, _, _, _, _, _, _, oS, F, ⟨e⟩, hF, hFact, -⟩ := hact.exists_diffeomorph
    (isConnected_iff_connectedSpace.2 hS.isOfType.connectedSpace)
  obtain ⟨K, T, hT, hdisj, hre, ⟨τ, k, hτ, hτF, hτr, hτt, hk, hτd⟩, hη⟩ :=
    exists_fibreKnot A.orientation oS F hg (hS.isOfType.of_homeomorph e.symm) hS.toIsCircleMap hF
      A.isTransverseCurve
  have hτact : ∀ c y, τ (act c y) = τ y := fun c y => by
    obtain ⟨p, rfl⟩ := F.surjective y
    exact (congrArg τ (hFact c p)).trans (hτF _ _ _)
  have hturn := turnedTube_eq_twist T 1 0
  -- the surgeries
  obtain ⟨N, f, ν, -, hN, -⟩ := A.exists_surgery T hT hre hdisj
  obtain ⟨C, f', ν', h, hC, hh, hCs, hC1, hCc⟩ := A.exists_surgery (T.twist fun _ => 1)
    (fun i => Tube.twist_preserves _ (hT i)) (fun p => by
      rw [← hturn]
      exact hre _) (by rwa [← hturn, solidTorus_turnedTube])
  rw [← hturn] at hC
  have : SecondCountableTopology A.Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) A.Y
  have hk0 : k ≠ 0 := fun h => by simp [h] at hk
  have hN0 : IsFramedSurgery A.orientation (fun _ : Unit => turnedTube (T 0) 0) N.orientation f
      fun _ => ν := by
    rwa [show turnedTube (T 0) 0 = T 0 from funext fun p => by simp [turnedTube]]
  obtain ⟨η, z, hηc, hηf, hηd, hηr, hηt⟩ := hη hN
  obtain ⟨G, hG, hCA, hCB⟩ := exists_isFramedSurgery_third hN hC
  obtain ⟨K', T', hT'⟩ := exists_tube_newCore hC
  have hcore : (GraphClasper.tubeCores fun _ : Unit => T 0) = range (K 0) := by
    simp only [GraphClasper.tubeCores, T.core, iUnion_const]
  have hAc : ∀ y ∈ A.curve, y ∉ GraphClasper.tubeCores fun _ : Unit => T 0 := fun y hy hc =>
    disjoint_left.1 hdisj hy (tubeCores_subset (T 0) zero_le_one hc)
  have hηA : ∀ y ∉ solidTorus (T 0), η (f y) = z * A.surface y := fun y hy =>
    hηf y fun hc =>
      hy (image_mono (prod_mono_right (closedBall_subset_closedBall (by norm_num))) hc)
  -- the surface in the first surgery
  have hw : IsOdd (f '' A.curve) η :=
    (isOdd_of_isTransverseCurve hS.toIsCircleMap A.isTransverseCurve A.odd_ncard).image
      (fun y hy => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        ((hN.1.isCompact_tubeCores.isClosed.isOpen_compl.eventually_mem (hAc y hy)).mono fun x hx =>
          hN.2.1.contMDiffAt (hN.1.isCompact_tubeCores.isClosed.isOpen_compl.mem_nhds hx))
        (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hN.2.2.2.1 y (hAc y hy))))
      (hN.2.2.1.mono hAc) fun y hy => hηA y (disjoint_left.1 hdisj hy)
  obtain ⟨c, hc, hcν⟩ := exists_isCircles_newCore hN
  have hdN : Disjoint (f '' A.curve) (range fun s : ℝ => ν (s, 0)) := disjoint_left.2 <| by
    rintro _ ⟨y, hy, rfl⟩ ⟨s, hs⟩
    exact hN.2.2.2.2.2.2.2.1 () s ⟨y, hAc y hy, hs.symm⟩
  obtain ⟨α, hB⟩ := (hw.union hcν (m := fun _ => 0) (fun _ => by simpa only [hc] using hηd)
    (by simp) hdN).exists_isOddSurface_of_isOfType hηc hηr hηt
  obtain ⟨α', hB'⟩ := hw.exists_isOddSurface_of_isOfType hηc hηr hηt
  -- the odd torus
  let ν'' := turnedTube (T 0) 1 ∘ turnOver ∘ halfDisc
  have hν'' : ∀ s : ℝ, ν'' (s, 0) = K 0 (-s) := fun s => by
    simp [ν'', turnedTube, turnOver, halfDisc, T.core]
  obtain ⟨c', hc', hcK⟩ := exists_isCircles_newCore hCA
  have hdA : Disjoint A.curve (range fun s : ℝ => ν'' (s, 0)) := disjoint_left.2 <| by
    rintro _ hy ⟨s, rfl⟩
    exact hAc _ hy (hcore ▸ ⟨-s, (hν'' s).symm⟩)
  have hA'S := hS.union hcK hdA <| by
    rintro _ ⟨s, rfl⟩ hs
    have h2 := hre (-s, 0)
    rw [T.core, ← hν'', hs] at h2
    norm_num at h2
  obtain ⟨α'', hτ''⟩ := exists_isOddSurface_union A.isTransverseCurve hτ hτr hτt
    (fun α hα => hA' ⟨hS, act, hact, _, hα, fun c y => by rw [hτact]⟩) hcK hdA
    (k := k * -1) (by simpa using hk) (by
      have h2 := hτd.comp continuous_neg (k := -1) fun t => by
        push_cast
        ring
      simpa only [hc', ν'', hν'', mul_neg] using h2)
  -- the surgeries on the new core
  have hsolid : solidTorus (T' 0) = solidTorus (ν' ∘ halfDisc) :=
    image_congr fun p hp => hT' p (mem_closedBall_zero_iff.1 hp.2)
  replace hCA := isFramedSurgery_congr hCA (κ' := fun _ => T' 0) fun _ t w hw => hT' (t, w) hw
  replace hCB := isFramedSurgery_congr hCB (κ' := fun _ => turnedTube (T' 0) 1) fun _ t w hw =>
    hT' _ (by rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hGf : ∀ y ∉ solidTorus (T' 0), G y ∉ T 0 '' (univ ×ˢ closedBall 0 (1 / 2)) ∧ f' (G y) = y :=
    fun y hy => by
      obtain ⟨p, hp, rfl⟩ := exists_eq_of_notMem_newTube hC (hsolid ▸ hy)
      rw [image_turnedTube] at hp
      rw [hG p fun hc => hp (tubeCores_subset (T 0) (by norm_num) hc)]
      exact ⟨hp, rfl⟩
  have hCd : Disjoint C.curve (solidTorus (T' 0)) :=
    hCc ▸ hsolid ▸ disjoint_newTube hC (by rwa [solidTorus_turnedTube])
  have hGC : G '' C.curve = A.curve := by
    rw [hCc, image_image]
    exact (image_congr fun y hy => hG y (hAc y hy)).trans (image_id' _)
  -- the classes of the surfaces
  have hclass : ∀ {X : Type} [TopologicalSpace X] {s : Set X} {θ θ' : X → ℂ} (a : ℝ),
      (∀ y ∈ s, θ' y = z * θ y) → SameClassOn s θ fun y => Complex.exp (-a * Complex.I) * θ' y :=
    fun {X _ s θ θ'} a h =>
    ((SameClassOn.const_mul z.norm_coe s θ).congr (fun _ _ => rfl) fun y hy => (h y hy).symm).trans
      (.const_mul (by simpa using Complex.norm_exp_ofReal_mul_I (-a)) s θ')
  have hGs : SameClassOn (solidTorus (T' 0))ᶜ C.surface (A.surface ∘ G) := SameClassOn.symm
    ⟨h ∘ G, hh.comp_continuousOn (hCA.2.1.continuousOn.mono
      (compl_subset_compl.2 (tubeCores_subset _ zero_le_one))), fun y hy => by
        obtain ⟨h2, h3⟩ := hGf y hy
        have h4 := hCs (G y) fun hc => h2 (tubeCores_subset (T 0) (by norm_num) (hcore ▸ hc))
        rwa [h3] at h4⟩
  have hπ : ∀ s, SameClassOn s A.grading fun _ => -1 := fun s =>
    ⟨fun _ => Real.pi, continuousOn_const, fun y _ => by rw [h1, one_mul, Complex.exp_pi_mul_I]⟩
  have hC1' : ∀ s, SameClassOn s C.grading fun _ => -1 := fun s =>
    (SameClassOn.refl s C.grading).congr (fun _ _ => rfl) fun y _ => hC1 y
  refine ⟨(hB.marked N.orientation).ungraded, C, (hA'S.marked A.orientation).ungraded,
    (hB'.marked N.orientation).ungraded,
    ⟨T 0, f, ν, f', ν', ⟨⟨K, T, rfl⟩, hN, hclass α hηA, hπ _, hdisj⟩,
      ⟨⟨K, _, hturn⟩, hC, ⟨h, hh.continuousOn, fun y hy => ?_⟩, ?_, ?_⟩, rfl, hCc⟩,
    ⟨T' 0, G, ν'', f ∘ G, turnedTube ν (-1) ∘ halfDisc, ⟨⟨K', T', rfl⟩, hCA, hGs, hC1' _, hCd⟩,
      ⟨⟨K', _, turnedTube_eq_twist T' 1 0⟩, hCB, ?_, hC1' _, ?_⟩, ?_, ?_⟩,
    ⟨hA'S, act, ⟨hact.toIsFreeCircleAction, hact.surface_act⟩, _, hτ'', fun c y => ?_⟩,
    ⟨_, .refl _ _, hB⟩, ⟨_, .refl _ _, hB'⟩,
    (finrank_integralH1_add_one_of_isFramedSurgery T hτ hk0 hτd 0 hN0).symm,
    (finrank_integralH1_add_one_of_isFramedSurgery T hτ hk0 hτd 1 hC).symm⟩
  · rw [solidTorus_turnedTube] at hy
    exact hCs y fun hc => hy (tubeCores_subset (T 0) zero_le_one (hcore ▸ hc))
  · exact (hπ _).congr (fun _ _ => rfl) fun y _ => (hC1 _).symm
  · rwa [solidTorus_turnedTube]
  · rw [solidTorus_turnedTube]
    exact hGs.trans (hclass α' fun y hy => hηf (G y) (hGf y hy).1)
  · rwa [solidTorus_turnedTube]
  · exact congrArg (· ∪ range fun s : ℝ => ν'' (s, 0)) hGC.symm
  · exact ((image_comp f G C.curve).trans (congrArg (f '' ·) hGC)).symm
  · exact congrArg (Complex.exp (-α'' * Complex.I) * ·) (hτact c y)

end FurtherProofs.InstantonKnot.Marked
