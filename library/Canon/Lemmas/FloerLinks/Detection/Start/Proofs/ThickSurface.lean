/-
Lemmas only: the thick Seifert surface of a knot in space from which the hierarchy starts.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.KnotStart
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.Parts
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.NegativePart
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Shift
import Canon.Lemmas.Port.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates

/-!
# The thick surface of a knot

The exterior of a knot cut along a Seifert surface of least genus, for a small width, leaves out a
compact part of space, the thick surface.  It is `height ≤ 0` for a smooth function, its edge is
divided by the zeros of a second one, which form a knot in the class of the given one, and the
rest of the sphere is a taut piece from which the hierarchy starts.

## Main definitions

* `FloerLinks.Detection.IsThickSurface`

## Main results

* `FloerLinks.Detection.exists_isThickSurface`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection

/-- The part `height ≤ 0` of space is a thick surface of the knot: it is compact, its edge is
regular and cut transversely by the zeros of `sign` in a knot of the class of `K`, the rest of
the sphere, with the same height and signs, is a taut piece ready for the hierarchy, and the
negative part of the edge is path connected and carries the loops of the thick surface. -/
structure IsThickSurface (K : Canon.Knot) (height sign : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  /-- The height is smooth. -/
  contDiff_height : ContDiff ℝ ∞ height
  /-- The sign is smooth. -/
  contDiff_sign : ContDiff ℝ ∞ sign
  /-- The thick surface is compact. -/
  isCompact : IsCompact {x | height x ≤ 0}
  /-- Its edge is regular. -/
  regular : ∀ x, height x = 0 → fderiv ℝ height x ≠ 0
  /-- The suture is cut out transversely. -/
  transverse : ∀ x, height x = 0 → sign x = 0 →
    Surjective (fderiv ℝ (fun y => (height y, sign y)) x)
  /-- The suture is a closed curve in the class of the knot. -/
  exists_suture : ∃ γ : Circle → EuclideanSpace ℝ (Fin 3),
    ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ γ ∧ Injective γ ∧
      range γ = {x | height x = 0 ∧ sign x = 0} ∧
      _root_.Knot.AmbientIsotopic K.1.sphereImage (range fun z => toSphereThree (γ z))
  /-- The rest of the sphere is a taut piece with connected edge, a suture and nothing to fill. -/
  exists_piece : ∃ P : Piece SphereThree, P.IsTaut ∧ IsConnected P.edge ∧ P.sutures.Nonempty ∧
    P.filled = ∅ ∧ (∀ x, P.height (toSphereThree x) = height x) ∧
    0 < P.height SphereThree.northPole ∧
    ∀ x, height x = 0 → (0 < P.sign (toSphereThree x) ↔ 0 < sign x) ∧
      (P.sign (toSphereThree x) = 0 ↔ sign x = 0)
  /-- Each signed part meets each component in a path connected set that carries its loops. -/
  exists_part : ∀ (b : Bool) a, height a ≤ 0 →
    ∃ A : Set (EuclideanSpace ℝ (Fin 3)),
      A ⊆ {x | height x = 0 ∧ 0 ≤ (bif b then 1 else -1) * sign x} ∧
      IsPathConnected A ∧
      (∀ x, height x = 0 → 0 ≤ (bif b then 1 else -1) * sign x →
        JoinedIn {x | height x ≤ 0} a x → x ∈ A) ∧
      (∀ x ∈ A, JoinedIn {x | height x ≤ 0} a x) ∧
      ∃ o ∈ A, ∀ p : Path o o, range p ⊆ {x | height x ≤ 0} →
        ∃ q : Path o o, range q ⊆ A ∧ ∃ F : Path.Homotopy p q, range F ⊆ {x | height x ≤ 0}

/-- A smooth function on the sphere read in space is smooth, and so is its differential
surjective where it was. -/
theorem comp_toSphereThree {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SphereThree → V} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g) :
    ContDiff ℝ ∞ (fun x => g (toSphereThree x)) ∧
      ∀ x, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) g (toSphereThree x)) →
        Surjective (fderiv ℝ (fun y => g (toSphereThree y)) x) := by
  refine ⟨contMDiff_iff_contDiff.1 (hg.comp contMDiff_toSphereThree), fun x hx => ?_⟩
  have h1 := mfderiv_comp x (hg.mdifferentiableAt (by simp))
    (contMDiff_toSphereThree.mdifferentiableAt (by simp) (x := x))
  rw [mfderiv_eq_fderiv] at h1
  intro v
  obtain ⟨u, rfl⟩ := hx v
  obtain ⟨w, rfl⟩ := ((isLocalDiffeomorphAt_toSphereThree x).mfderivToContinuousLinearEquiv
    (by simp)).surjective u
  exact ⟨w, congrArg (fun T => T w) h1⟩

/-- **Every knot has a thick surface** of least genus. -/
theorem exists_isThickSurface {K : Canon.Knot} (F : SeifertSurface K.1) {g : ℕ}
    (hg : K.1.HasSeifertGenus g) (hF : F.HasGenus g) :
    ∃ height sign, IsThickSurface K height sign := by
  obtain ⟨τ, E, φ, hX⟩ := exists_isSurfaceExterior F
  set np := SphereThree.northPole
  -- the point at infinity is off the sheet and off the tube
  have hnr : ∀ x, toSphereThree x ≠ np := toSphereThree_ne_northPole
  have hnh : 1 ≤ E.height np := hX.one_le_height np fun ⟨p, _, h⟩ => hnr _ h
  have hng : 0 < Piece.cutGauge φ np := (Complex.normSq_nonneg _).lt_of_ne' fun h => by
    have h1 : φ np = 1 := sub_eq_zero.1 (Complex.normSq_eq_zero.1 h)
    obtain ⟨x, -, hx⟩ := hX.sheet_eq.le (show np ∈ E.sheet φ from ⟨zero_le_one.trans hnh, h1⟩)
    exact hnr x hx
  obtain ⟨ε, ⟨⟨P, hadm, hheight, hsign, ⟨w₀, hw1, hw2, hsut⟩, ht, hE, hne, hf⟩, hε⟩,
      hpart⟩ :=
    (((hX.eventually_exists_taut_unfilled hg hF).and
      (Ioo_mem_nhdsGT (mul_pos hng (zero_lt_one.trans_le hnh)))).and
        (eventually_all.2 fun b => eventually_part_of_isTubeAngle
          (isTubeAngle_of_isSurfaceExterior hX) hX.sign_eq hX.isSheet b)).exists
  have hnV : ∀ y, E.cutHeight φ ε y ≤ 0 → y ≠ np := fun y hy h => by
    subst h
    simp only [Piece.cutHeight] at hy
    linarith [hε.2]
  have hcs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (E.cutSign φ) := Piece.contMDiff_cutSign hX.isSheet.contMDiff
  have hch : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (E.cutHeight φ ε) :=
    Piece.contMDiff_cutHeight hX.isSheet.contMDiff ε
  refine ⟨fun x => E.cutHeight φ ε (toSphereThree x), fun x => E.cutSign φ (toSphereThree x),
    (comp_toSphereThree hch).1, (comp_toSphereThree hcs).1, ?_, fun x hx h => ?_,
    fun x hx hs => ?_, ?_, ?_, fun b => ?_⟩
  · have hc : IsCompact {y : SphereThree | E.cutHeight φ ε y ≤ 0} :=
      (isClosed_le hch.continuous continuous_const).isCompact
    refine (isOpenEmbedding_toSphereThree.isInducing.isCompact_preimage' hc ?_)
    intro y hy
    rw [range_toSphereThree]
    exact hnV y hy
  · have hreg := (hadm.2 ε ⟨hadm.1, le_rfl⟩).1.regular _ hx
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hreg
    have hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (E.cutHeight φ ε) (toSphereThree x)) := by
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (E.cutHeight φ ε) (toSphereThree x)
      have hv' : D v ≠ 0 := hv
      intro r
      exact ⟨((show ℝ from r) / D v) • v, (D.map_smul _ _).trans (div_mul_cancel₀ _ hv')⟩
    obtain ⟨u, hu⟩ := (comp_toSphereThree hch).2 x hs (1 : ℝ)
    rw [h] at hu
    exact zero_ne_one hu
  · exact (comp_toSphereThree (hch.prodMk_space hcs)).2 x
      ((hadm.2 ε ⟨hadm.1, le_rfl⟩).2 _ hx hs)
  · have hτ := hX.isOpenEmbedding
    refine ⟨fun z => τ (z, w₀), hX.contMDiff.comp (contMDiff_id.prodMk contMDiff_const),
      fun a b h => congrArg Prod.fst (hτ.injective h), ?_, ?_⟩
    · ext x
      have hmem : x ∈ range (fun z => τ (z, w₀)) ↔ toSphereThree x ∈ P.sutures := by
        rw [hsut]
        exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg toSphereThree hz⟩,
          fun ⟨z, hz⟩ => ⟨z, toSphereThree_injective hz⟩⟩
      rw [hmem]
      show P.height (toSphereThree x) = 0 ∧ P.sign (toSphereThree x) = 0 ↔ _
      rw [hheight]
      exact ⟨fun h => ⟨h.1, ((hsign _ (show P.height _ = 0 by rw [hheight]; exact h.1)).2).1 h.2⟩,
        fun h => ⟨h.1, ((hsign _ (show P.height _ = 0 by rw [hheight]; exact h.1)).2).2 h.2⟩⟩
    · have h := ambientIsotopic_core_parallel (isOpenEmbedding_toSphereThree.comp hτ) w₀
      rwa [show (range fun z : Circle => (toSphereThree ∘ τ) (z, 0)) = K.1.sphereImage from
        hX.isSeifertFramedTube.1.range_core] at h
  · refine ⟨P, ht, hE, hne, hf, fun x => by rw [hheight], ?_, fun x hx => ?_⟩
    · rw [hheight]
      simp only [Piece.cutHeight]
      linarith [hε.2]
    · exact hsign _ (show P.height _ = 0 by rw [hheight]; exact hx)
  · exact exists_part_of_inverse (g := ofSphereThree) (g' := toSphereThree)
      (contMDiffOn_ofSphereThree.continuousOn.mono fun y hy => hnV y hy)
      continuous_toSphereThree.continuousOn
      (fun y hy => by rw [toSphereThree_ofSphereThree (hnV y hy)]; simp [show _ ≤ _ from hy])
      (fun x hx => ⟨hx, ofSphereThree_toSphereThree x⟩) b (hpart b)

end FloerLinks.Detection

end
