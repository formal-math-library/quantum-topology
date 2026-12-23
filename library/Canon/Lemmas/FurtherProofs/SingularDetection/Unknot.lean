/-
The reduced singular instanton homology of a link and of the unknot.
-/
import Canon.InstantonFloer.Natural
import Canon.Knot.Complement
import Canon.Lemmas.GaugeAnalysis.NaturalExamples.HopfChart
import Canon.Lemmas.InstantonFloer.GreatDisk
import Canon.Lemmas.InstantonFloer.HopfBall
import Canon.Lemmas.Manifold.ComplementCurves
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.DifferentialSquare
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Homology
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Independence
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.HopfBalls
import Canon.Lemmas.FurtherProofs.SingularDetection.ArcLinks
import Canon.Lemmas.FurtherProofs.SingularDetection.Disks
import Canon.Lemmas.FurtherProofs.SingularDetection.Hopf
import Canon.Lemmas.FurtherProofs.SingularForms.Presents
import Canon.Lemmas.FurtherProofs.SingularForms.Transport
import Canon.Lemmas.FurtherProofs.SingularSigns.Slices
import Canon.Lemmas.FurtherProofs.SingularDetection.Unknot.Basic

/-!
# Reduced and unreduced singular instanton homology of links

The complex of a link in the three-sphere with an arc is that of a closed orbifold.  So the square
of its differential is zero and its homology does not depend on the auxiliary data.  The reduced
homology is the same for isotopic links, and infinite cyclic for the unknot; the unreduced homology
of the empty link is infinite cyclic.

## Main results

* `SingularInstanton.floerDifferential_floerDifferential`: the square of the differential.
* `SingularInstanton.nonempty_homologyOfBoundary_floerDifferential_equiv`: the homology does not
  depend on the auxiliary data.
* `SingularInstanton.nonempty_reducedHomology_equiv`: the reduced homology of isotopic links.
* `SingularInstanton.nonempty_reducedHomology_equiv_int`: the reduced homology of the unknot.
* `SingularInstanton.nonempty_homologyOfBoundary_greatHopf_equiv_int`: the Hopf link with its arc.
* `SingularInstanton.nonempty_unreducedHomology_equiv`: the unreduced homology does not depend on
  the ball.
* `SingularInstanton.nonempty_unreducedHomology_equiv_int`: the unreduced homology of the empty
  link.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set SingularInstanton

noncomputable section

namespace SingularInstanton

open FurtherProofs.Orbifold

section

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ A₀' : Form}

/-- The chain group is free of finite rank. -/
theorem exists_nonempty_floerChain_equiv (a : AuxData Γ A₀) (J : TangentField Γ.link) :
    ∃ k, Nonempty (FloerChain a J ≃+ (Fin k →₀ ℤ)) := by
  obtain ⟨N, -, e, -⟩ := exists_presents a J
  exact ⟨_, ⟨e.trans (Finsupp.domCongr (Finite.equivFin N.Generator))⟩⟩

/-- **The square of the differential** is zero. -/
theorem floerDifferential_floerDifferential (a : AuxData Γ A₀) (J : TangentField Γ.link)
    (x : FloerChain a J) : floerDifferential a J (floerDifferential a J x) = 0 := by
  obtain ⟨N, -, e, he⟩ := exists_presents a J
  refine e.injective ?_
  have h1 (c : N.Generator →₀ ℤ) : Finsupp.liftAddHom (fun s => zmultiplesHom (N.Generator →₀ ℤ)
      (Finsupp.equivFunOnFinite.symm (N.differential s))) c = N.boundary c := rfl
  rw [he, he, h1, h1, map_zero]
  refine DFunLike.coe_injective ?_
  rw [FloerSlice.boundary, FloerSlice.coe_ofMatrix, FloerSlice.coe_ofMatrix, Matrix.vecMul_vecMul,
    N.differential_mul_self, Matrix.vecMul_zero]
  rfl

/-- **The homology does not depend on the auxiliary data.** -/
theorem nonempty_homologyOfBoundary_floerDifferential_equiv (a : AuxData Γ A₀) (a' : AuxData Γ A₀')
    (J J' : TangentField Γ.link) : Nonempty (homologyOfBoundary (floerDifferential a J) ≃+
      homologyOfBoundary (floerDifferential a' J')) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_presents_equiv_homology a J
  obtain ⟨N', hN', ⟨e'⟩⟩ := exists_presents_equiv_homology a' J'
  obtain ⟨f⟩ := FloerSlice.nonempty_equiv_of_presents hN hN'
  exact ⟨e.trans (f.trans e'.symm)⟩

end

/-- **The reduced homology** is the same for isotopic links, all basepoints on one component, all
meridian disks and all auxiliary data. -/
theorem nonempty_reducedHomology_equiv {n : ℕ}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : K.IsotopicB K') {i : Fin n} {t t' : ℝ} {v : TangentSpace (𝓡 3) (K i t)}
    {v' : TangentSpace (𝓡 3) (K' i t')} {A₀ A₀' : Form} (D : MeridianDisk K i t v)
    (D' : MeridianDisk K' i t' v') (a : AuxData D.arcLink A₀) (a' : AuxData D'.arcLink A₀')
    (J : TangentField D.arcLink.link) (J' : TangentField D'.arcLink.link) :
    Nonempty (reducedHomology D a J ≃+ reducedHomology D' a' J') := by
  obtain ⟨Φ, hΦ, hc, hd⟩ := MeridianDisk.exists_diffeomorph_link hK D D'
  obtain ⟨hl, ha⟩ := image_arcLink hc hd
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_presents_equiv_homology a J
  obtain ⟨N', hN', ⟨e'⟩⟩ := exists_presents_equiv_homology a' J'
  obtain ⟨f⟩ := FloerSlice.nonempty_equiv_of_presents (hN.map hΦ hl ha) hN'
  exact ⟨e.trans (f.trans e'.symm)⟩

/-- **The homology of the Hopf link** of two great circles with its arc is infinite cyclic. -/
theorem nonempty_homologyOfBoundary_greatHopf_equiv_int {A₀ : Form} (a : AuxData greatHopf A₀)
    (J : TangentField greatHopf.link) :
    Nonempty (homologyOfBoundary (floerDifferential a J) ≃+ ℤ) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_presents_equiv_homology a J
  obtain ⟨N', ⟨ζ, j, G, A, R, hζ, hs, ht, hj, hA, hF⟩, ⟨e'⟩⟩ := exists_presents_greatDisk
  rw [IsDefiningFunction, greatDisk_arcLink_link] at hζ
  rw [greatDisk_complement] at hF
  obtain ⟨f⟩ := FloerSlice.nonempty_equiv_of_presents hN
    ⟨ζ, j, G, A, R, hζ, hs, ht, hj, isSingularModel_greatDisk_iff.1 hA, hF⟩
  exact ⟨e.trans (f.trans e')⟩

/-- **The links and arcs of two balls** away from a link are carried to each other. -/
theorem exists_diffeomorph_arcLink_hopfBall {n : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (B B' : HopfBall K) :
    ∃ Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
        Φ '' B.arcLink.link.carrier = B'.arcLink.link.carrier ∧
        Φ '' (B.arcLink.arc '' Icc 0 1) = B'.arcLink.arc '' Icc 0 1 := by
  have hn (B : HopfBall K) (p : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ ≤ 1) : B p ∉ K.carrier :=
    fun h => by
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      exact B.apply_ne hp i s hs.symm
  have hS : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) _ _)
  have hc : IsPreconnected (K.carrier)ᶜ := by
    rw [compl_eq_univ_sdiff]
    exact Manifold.isPreconnected_sdiff_of_curves (I := 𝓡 3) (by simp) isOpen_univ
      isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint)
      (c := fun i => K i) (D := fun _ => univ) (fun _ => isOpen_univ)
      (fun i => ((K.contMDiff i).of_le (by simp)).contMDiffOn)
      (by simp [Knot.Link.carrier])
  obtain ⟨Φ, hΦ, hK, h1, h2, h3⟩ := FurtherProofs.SingularCube.exists_diffeomorph_hopfBall B B'
    K.isClosed_carrier hc (hn B) (hn B')
  have h4 (B : HopfBall K) : B.arcLink.link.carrier =
      (K.carrier ∪ range fun θ => B (ballCircle θ)) ∪
        (fun w => B (ballDisk w)) '' Metric.sphere 0 1 := by
    have h5 : (fun w => B (ballDisk w)) '' Metric.sphere 0 1 =
        range (B.arcLink.link (Fin.last _)) := by
      rw [← Complex.range_exp_mul_I, ← range_comp]
      exact congrArg range (funext fun θ => (B.arcLink_link_last θ).symm)
    ext x
    have h6 : range (B.arcLink.link (Fin.last n).castSucc) = range fun θ => B (ballCircle θ) :=
      congrArg range (funext B.arcLink_link_castSucc_last)
    simp only [h5, ← h6, Knot.Link.carrier, mem_iUnion, mem_union]
    rw [Fin.exists_iff_castSucc, Fin.exists_iff_castSucc, or_comm, or_comm (a := x ∈ _)]
    have h7 (i : Fin n) : B.arcLink.link i.castSucc.castSucc = K i :=
      funext (B.arcLink_link_castSucc_castSucc i)
    exact or_congr_left (or_congr_left (exists_congr fun i => by rw [h7]))
  refine ⟨Φ, hΦ, ?_, ?_⟩
  · rw [h4, h4, image_union, image_union, h1, h2]
    congr 2
    exact (image_congr hK).trans (image_id _)
  · rw [image_image]
    exact image_congr fun s hs => h3 s hs

/-- **The unreduced homology** of a link does not depend on the ball and the auxiliary data. -/
theorem nonempty_unreducedHomology_equiv {n : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ A₀' : Form}
    {B B' : HopfBall K} (a : AuxData B.arcLink A₀) (a' : AuxData B'.arcLink A₀')
    (J : TangentField B.arcLink.link) (J' : TangentField B'.arcLink.link) :
    Nonempty (unreducedHomology B a J ≃+ unreducedHomology B' a' J') := by
  obtain ⟨Φ, hΦ, hl, ha⟩ := exists_diffeomorph_arcLink_hopfBall B B'
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_presents_equiv_homology a J
  obtain ⟨N', hN', ⟨e'⟩⟩ := exists_presents_equiv_homology a' J'
  obtain ⟨f⟩ := FloerSlice.nonempty_equiv_of_presents (hN.map hΦ hl ha) hN'
  exact ⟨e.trans (f.trans e'.symm)⟩

open GaugeAnalysis.NaturalExamples in
/-- The link and the arc of the ball `hopfChartBall` fill the sets of those of the hemisphere. -/
theorem image_arcLink_hopfChartBall :
    greatDisk.arcLink.link.carrier = hopfChartBall.arcLink.link.carrier ∧
      greatDisk.arcLink.arc '' Icc 0 1 = hopfChartBall.arcLink.arc '' Icc 0 1 := by
  have h1 {S S' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      (h : Subtype.val '' S = Subtype.val '' S') : S = S' :=
    image_injective.2 Subtype.val_injective h
  refine ⟨h1 ?_, h1 ?_⟩
  · simp only [Knot.Link.carrier, image_iUnion, ← range_comp]
    exact iUnion_congr fun i => (by
      rw [greatDisk_arcLink_link]
      exact congrArg range (funext fun θ => greatHopf_link_apply i θ) : _ = _).trans
        (carrier_hopfChartBall i).symm
  · rw [image_image, image_image]
    refine Eq.trans ((image_congr fun s _ => greatDisk_arcCoe s).trans ?_)
      image_chartUnit_radius.symm
    rw [← image_image greatHopf.arcCoe, radiusParam_image.1]
    exact image_congr fun s _ => greatHopf_arcCoe s

open GaugeAnalysis.NaturalExamples in
/-- **The unreduced homology of the empty link** is infinite cyclic. -/
theorem nonempty_unreducedHomology_equiv_int
    {B : HopfBall (Knot.trivialLink 0).toSphere} {A₀ : Form} (a : AuxData B.arcLink A₀)
    (J : TangentField B.arcLink.link) : Nonempty (unreducedHomology B a J ≃+ ℤ) := by
  obtain ⟨hl, ha⟩ := image_arcLink_hopfChartBall
  obtain ⟨Φ, hΦ, hl', ha'⟩ := exists_diffeomorph_arcLink_hopfBall hopfChartBall B
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_presents_equiv_homology a J
  obtain ⟨N', hN', ⟨e'⟩⟩ := exists_presents_greatDisk
  obtain ⟨f⟩ := FloerSlice.nonempty_equiv_of_presents hN
    (hN'.map hΦ (hl.symm ▸ hl') (ha.symm ▸ ha'))
  exact ⟨e.trans (f.trans e')⟩

end SingularInstanton
