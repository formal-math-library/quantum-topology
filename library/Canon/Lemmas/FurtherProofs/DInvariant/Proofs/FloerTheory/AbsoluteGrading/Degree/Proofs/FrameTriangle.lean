import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.Proofs.TripleTransport
import Canon.Lemmas.FloerAnalysis.Triangle.Multiplicity
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Fields
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Frame.ExistsTriple
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.TriangleLaw

/-!
# The law of triangles

A pointed triple is the image of three systems of a model in general position, and its three pairs
are read in the frames of the two diffeomorphisms and their composite.  The diffeomorphism from
the model keeps the number `μ - 2 n_z` of the classes of triangles, hence the square of the first
Chern class, and it keeps the signature.  So the law of triangles of the values in a model is the
law of triangles of the degree.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.IsGeneralTriple.hasShiftedIndex_pull`:
  the number read in the model.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.modelDegree_triangle`: **the law of
  triangles.** -/

open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.FlavourLevels

open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)

open FloerAnalysis.SymFamily (symmetricMap symmetricMap_mk symmetricMap_symm_apply
  hasMultiplicity_symmetricMap mapsTo_symmetricMap)

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

variable {n : ℕ} {M : GradingModel n} {s u : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}

/-- Three systems in general position form a pointed triple. -/
theorem IsGeneralTriple.isPointedTriple (h : M.IsGeneralTriple s u) :
    IsPointedTriple M.circle (M.movedCircle s) (M.movedCircle (u.trans s)) M.base := by
  have hmem := tripleMaps_mem (M := M) h.first.mem h.second.mem
  have hatt : ∀ {r : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}, r ∈ M.fixedGroup →
      IsAttachingFamily (M.movedCircle r) M.base := fun {r} hr => by
    have hr' := MirrorDegree.isAttachingFamily_moved (g := r) M.circle_attaching
    rwa [show r M.base = M.base from hr.2 (mem_of_mem_nhds M.disc_mem)] at hr'
  refine ⟨M.isOfType, M.circle_attaching, hatt (hmem 1), hatt (hmem 2), h.first.transverse,
    h.third.transverse, fun i j t t' e h0 => ?_, eq_empty_iff_forall_notMem.2 ?_⟩
  · have key : ∀ σ : SignType, (σ : ℤ) = 0 → σ = 0 := by decide
    exact h.crosses 1 2 (by decide) i j t t' e (sign_eq_zero_iff.1 (key _ h0))
  · rintro p ⟨⟨hp, hp'⟩, hp''⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp'
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp''
    exact disjoint_left.1 (h.no_triple i j k) ⟨hi, hj⟩ hk

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
  (φ : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)

/-- The number `μ - 2 n_z` of a class of triangles of the model is that of the image class. -/
theorem IsGeneralTriple.hasShiftedIndex_push (h : M.IsGeneralTriple s u)
    (hφ : IsOrientationPreservingOn φ univ) {x y v : SymmetricProductSpace M.Surface n}
    {ψ : TriangleClass (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s))
      (torus (range ∘ M.movedCircle (u.trans s))) x y v} {F : ℤ}
    (hF : HasShiftedIndex M.base ψ F) :
    HasShiftedIndex (φ M.base) (mapTriangleClass (symmetricMap φ)
      (mapsTo_torus_carried φ M.circle) (mapsTo_torus_carried φ (M.movedCircle s))
      (mapsTo_torus_carried φ (M.movedCircle (u.trans s))) ψ) F := by
  obtain ⟨p, rfl⟩ : ∃ p, y = SymmetricProductSpace.mk (s ∘ p) := by
    obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective y
    exact ⟨s.symm ∘ q, congrArg _ (funext fun k => (s.apply_symm_apply (q k)).symm)⟩
  obtain ⟨⟨w, hw⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := M.circle) (b := M.movedCircle s)
    (c := M.movedCircle (u.trans s)) hw
  obtain ⟨va, hva⟩ : ∃ r, IsBoundaryLift M.circle w (-(π / 2)) (π / 2) r :=
    exists_isBoundaryLift M.circle_attaching.isCurveFamily (hedge 0 (by omega))
  obtain ⟨vc, hvc⟩ : ∃ r, IsBoundaryLift (M.movedCircle (u.trans s)) w (π / 2) π r :=
    exists_isBoundaryLift (M.isCurveFamily_movedCircle _) (hedge 1 (by omega))
  obtain ⟨vb, hvb⟩ : ∃ r, IsBoundaryLift (M.movedCircle s) w π (3 * π / 2) r :=
    exists_isBoundaryLift (M.isCurveFamily_movedCircle _) (hedge 2 (by omega))
  obtain ⟨hx, hx', hy, hy', hv, hv'⟩ := mk_lift_ends hw hva hvc hvb
  obtain ⟨K, hK⟩ := h.exists_data hx hx' hy hy' hv hv' fun _ _ => true
  have hT : ∀ g : Fin n → Circle → M.Surface, orient (fun _ => true) g = g := fun g =>
    funext fun k => rfl
  have hA : IsSystemData K _ M.base M.circle := hT M.circle ▸ hK.system 0
  have hB : IsSystemData K _ M.base (M.movedCircle s) := hT (M.movedCircle s) ▸ hK.system 1
  have hC : IsSystemData K _ M.base (M.movedCircle (u.trans s)) :=
    hT (M.movedCircle (u.trans s)) ▸ hK.system 2
  have hτa := hK.tether 0
  have hτb := hK.tether 1
  have hτc := hK.tether 2
  simp only [hT] at hτa hτb hτc
  have hs := M.circle_attaching.1
  have hmem := tripleMaps_mem (M := M) h.first.mem h.second.mem
  exact hasShiftedIndex_mapTriangleClass φ hφ hK.index hA hB hC hs
    (fun k => (hs k).diffeomorph_comp s) (fun k => (hs k).diffeomorph_comp (u.trans s))
    (h.crosses 0 1 (by decide)) (h.crosses 1 2 (by decide)) (h.crosses 0 2 (by decide))
    hτa hτb hτc (fun q hq => Or.inl (Or.inl (Or.inr (Or.inr hq))))
    (fun q hq => by
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hq
      exact Or.inl (Or.inr (mem_image_of_mem s (Or.inr (Or.inr
        (SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩))))))
    (fun q hq => Or.inr (Or.inr (Or.inr hq))) hK.sum_sign
    (fun q hq => by
      obtain ⟨γ, hγ, h₀, h₁, hd⟩ := M.exists_path_to_zero (hK.zeros_eq ▸ hq)
      refine ⟨γ, hγ, h₀, h₁, fun r hr => ?_⟩
      rcases hr with hr | hr | hr <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hr
      exacts [M.notMem_movedCircle (hmem 0) (hd r) k hk,
        M.notMem_movedCircle (hmem 1) (hd r) k hk, M.notMem_movedCircle (hmem 2) (hd r) k hk])
    hF

variable {a b c : Fin n → Circle → T}
  {hα : MapsTo (symmetricMap φ.symm) (torus (range ∘ a)) (torus (range ∘ M.circle))}
  {hβ : MapsTo (symmetricMap φ.symm) (torus (range ∘ b)) (torus (range ∘ M.movedCircle s))}
  {hγ : MapsTo (symmetricMap φ.symm) (torus (range ∘ c))
    (torus (range ∘ M.movedCircle (u.trans s)))}

/-- **The number `μ - 2 n_z` read in the model**: a class of triangles of the image triple and its
preimage have the same number. -/
theorem IsGeneralTriple.hasShiftedIndex_pull (h : M.IsGeneralTriple s u)
    (hφ : IsOrientationPreservingOn φ univ) (hT : IsPointedTriple a b c (φ M.base))
    (ha : ∀ i, range (φ ∘ M.circle i) = range (a i))
    (hb : ∀ i, range (φ ∘ M.movedCircle s i) = range (b i))
    (hc : ∀ i, range (φ ∘ M.movedCircle (u.trans s) i) = range (c i))
    {X Y V : SymmetricProductSpace T n}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) X Y V} {F : ℤ}
    (hF : HasShiftedIndex (φ M.base) ψ F) :
    HasShiftedIndex M.base (mapTriangleClass (symmetricMap φ.symm) hα hβ hγ ψ) F := by
  obtain ⟨μ, m, hμ, ⟨w, hw, rfl, hm⟩, rfl⟩ := hF
  have hφ' : IsOrientationPreservingOn φ.symm univ := fun q _ =>
    BP.det_mfderiv_symm_pos φ (fun r => hφ r (mem_univ r)) q
  have hm₀ := hasMultiplicity_symmetricMap φ.symm hφ' hm
  rw [φ.symm_apply_apply] at hm₀
  have hw₀ := isWhitneyTriangle_map (symmetricMap φ.symm) hα hβ hγ hw
  obtain ⟨μ₀, hμ₀, -⟩ := Polygon.existsUnique_isTriangleIndex M.circle_attaching.isCurveFamily
    (M.isCurveFamily_movedCircle s) (M.isCurveFamily_movedCircle (u.trans s))
    (h.crosses 0 1 (by decide)) (h.crosses 1 2 (by decide)) (h.crosses 0 2 (by decide))
    (Quot.mk _ ⟨(symmetricMap φ.symm).comp w, hw₀⟩)
  refine ⟨μ₀, m, hμ₀, ⟨_, hw₀, rfl, hm₀⟩, ?_⟩
  -- the image of the preimage is the class itself
  have key : ∀ {A B C : Fin n → Set T} {x y v : SymmetricProductSpace T n}
      {w' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace T n)}
      (hw' : IsWhitneyTriangle (torus A) (torus B) (torus C) x y v w') (μ' m' : ℤ),
      A = range ∘ a → B = range ∘ b → C = range ∘ c → x = X → y = Y → v = V → w' = w →
      IsTriangleIndex A B C (Quot.mk _ ⟨w', hw'⟩ : TriangleClass (torus A) (torus B) (torus C)
        x y v) μ' →
      IsTriangleMultiplicity (φ M.base) (Quot.mk _ ⟨w', hw'⟩ :
        TriangleClass (torus A) (torus B) (torus C) x y v) m' → μ' = μ ∧ m' = m := by
    rintro A B C x y v w' hw' μ' m' rfl rfl rfl rfl rfl rfl rfl hμ' hm'
    obtain ⟨hTa, hTb, hTc, hab, hac, hbc⟩ := hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1,
      hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1
    refine ⟨(Polygon.existsUnique_isTriangleIndex
        (Diag.isCurveFamily_of_isSmoothEmbedding hTa.1 hTa.2.1)
        (Diag.isCurveFamily_of_isSmoothEmbedding hTb.1 hTb.2.1)
        (Diag.isCurveFamily_of_isSmoothEmbedding hTc.1 hTc.2.1)
        (SmallTranslate.crosses_of_isTransversePair hab)
        (SmallTranslate.crosses_of_isTransversePair hbc)
        (SmallTranslate.crosses_of_isTransversePair hac) _).unique hμ' hμ,
      isTriangleMultiplicity_unique (fun k => ⟨fun e => hTa.2.2.2 (mem_iUnion.2 ⟨k, e⟩),
        fun e => hTb.2.2.2 (mem_iUnion.2 ⟨k, e⟩), fun e => hTc.2.2.2 (mem_iUnion.2 ⟨k, e⟩)⟩)
        hm' ⟨_, hw', rfl, hm⟩⟩
  obtain ⟨μ', m', hμ', hm', e⟩ := h.hasShiftedIndex_push φ hφ
    (show HasShiftedIndex M.base (Quot.mk _ ⟨(symmetricMap φ.symm).comp w, hw₀⟩ :
      TriangleClass (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s))
        (torus (range ∘ M.movedCircle (u.trans s))) _ _ _) (μ₀ - 2 * m) from
      ⟨μ₀, m, hμ₀, ⟨_, hw₀, rfl, hm₀⟩, rfl⟩)
  have hback : ∀ q : SymmetricProductSpace T n, symmetricMap φ (symmetricMap φ.symm q) = q :=
    fun q => symmetricMap_symm_apply φ.symm q
  obtain ⟨rfl, rfl⟩ := key (isWhitneyTriangle_map (symmetricMap φ) (mapsTo_torus_carried φ _)
      (mapsTo_torus_carried φ _) (mapsTo_torus_carried φ _) hw₀) μ' m' (funext ha) (funext hb)
    (funext hc) (hback X) (hback Y) (hback V) (ContinuousMap.ext fun z => hback (w z)) hμ' hm'
  exact e.symm

/-- The law of triangles with the middle vertex named. -/
theorem HasValue.triangle_of_eq (hn : 0 < n) (h : M.IsGeneralTriple s u)
    {x y v : SymmetricProductSpace M.Surface n} {p : Fin n → M.Surface}
    (hy : y = SymmetricProductSpace.mk (s ∘ p))
    {ψ : TriangleClass (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s))
      (torus (range ∘ M.movedCircle (u.trans s))) x y v}
    {F : ℤ} (hF : HasShiftedIndex M.base ψ F) {q : ℚ} (hq : HasTriangleChernSquare M.base ψ q)
    {σ : ℤ}
    (hσ : IsTripleSignature M.circle (M.movedCircle s) (M.movedCircle (u.trans s)) M.base σ)
    {qx qy qv : ℚ} (hqx : M.HasValue s x qx)
    (hqy : M.HasValue u (SymmetricProductSpace.mk p) qy) (hqv : M.HasValue (u.trans s) v qv)
    (hcx : M.IsCentredAt s x) (hcy : M.IsCentredAt u (SymmetricProductSpace.mk p))
    (hcv : M.IsCentredAt (u.trans s) v) :
    qx + qy - qv = F + n / 2 - q / 4 + 3 / 4 * σ := by
  subst hy
  exact HasValue.triangle hn h h.isPointedTriple hF hq hσ hqx hqy hqv hcx hcy hcv

end GradingModel

variable {Ms : GradingModels}

/-- **The law of triangles**: along a class of triangles of a pointed triple with torsion at its
vertices the degree changes by the degree of the middle vertex less half the genus, less the
number `μ - 2 n_z`, and by `(c₁² - 3 σ) / 4`. -/
theorem modelDegree_triangle (D : PointedDiagram)
    (hA : IsTetherAction (GradingModel.Symmetry.readingHom (Ms D.d D.d_pos))
      GradingModel.Symmetry.tetherVector GradingModel.Symmetry.symmetryNumber)
    (hround : (Ms D.d D.d_pos).HasRoundDisc) {a b c : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D b) (hc : IsDiagramFamily D c)
    (hab : CurveFamily.Crosses a b) (hbc : CurveFamily.Crosses b c)
    (hac : CurveFamily.Crosses a c) (m : Fin D.k) (x : (withCircles ha hb hab).Generator)
    (θ : (withCircles hb hc hbc).Generator) (y : (withCircles ha hc hac).Generator)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 θ.1 y.1)
    (F : ℤ) (q : ℚ) (σ : ℤ) (hk : D.k = 1) (hT : IsPointedTriple a b c (D.w m))
    (hx : IsTorsionAt (withCircles ha hb hab) x) (hθ : IsTorsionAt (withCircles hb hc hbc) θ)
    (hy : IsTorsionAt (withCircles ha hc hac) y) (hF : HasShiftedIndex (D.w m) ψ F)
    (hq : HasTriangleChernSquare (D.w m) ψ q) (hσ : IsTripleSignature a b c (D.w m) σ) :
    modelDegree Ms (withCircles ha hc hac) y - modelDegree Ms (withCircles ha hb hab) x =
      modelDegree Ms (withCircles hb hc hbc) θ - (D.d : ℚ) / 2 - F + (q - 3 * σ) / 4 := by
  set M := Ms D.d D.d_pos
  have hsys : ∀ {g : Fin D.d → Circle → D.Surface}, IsAttachingFamily g (D.w m) →
      IsPointedSystem (D.w m) g := fun hg =>
    ⟨hT.1, hg.1, hg.2.1, fun i hi => hg.2.2.2 (mem_iUnion.2 ⟨i, hi⟩),
      ⟨⟨D.w m, hg.2.2.2⟩, hg.2.2.1⟩⟩
  obtain ⟨e, s, u, he, hgen, hez, hea, heb, hec⟩ := M.exists_generalTriple (hsys hT.2.1)
    (hsys hT.2.2.1) (hsys hT.2.2.2.1) hab hbc hac hT.2.2.2.2.2.2.2 hround.exists_round
  have hw : range D.w = {e M.base} := by
    rw [hez]
    refine eq_singleton_iff_unique_mem.2 ⟨mem_range_self m, ?_⟩
    rintro _ ⟨i, rfl⟩
    have := i.2
    have := m.2
    exact congrArg D.w (Fin.ext (by omega))
  have hsz : s M.base = M.base := hgen.first.mem.2 (mem_of_mem_nhds M.disc_mem)
  have hframe₁ : IsFrame (withCircles ha hb hab) M e s :=
    ⟨he, hgen.first, hw, congrArg range (funext hea), congrArg range (funext heb)⟩
  have hframe₂ : IsFrame (withCircles hb hc hbc) M (s.trans e) u :=
    ⟨fun p _ => det_trans_pos (fun r => hgen.first.mem.1 r (mem_univ r))
        (fun r => he r (mem_univ r)) p, hgen.second,
      by show range D.w = {e (s M.base)}; rw [hsz]; exact hw,
      congrArg range (funext heb), congrArg range (funext hec)⟩
  have hframe₃ : IsFrame (withCircles ha hc hac) M e (u.trans s) :=
    ⟨he, hgen.third, hw, congrArg range (funext hea), congrArg range (funext hec)⟩
  obtain ⟨px, wx, qx, hpx, hwx, hqx⟩ := hframe₁.exists_hasValue x
  obtain ⟨pθ, wθ, qθ, hpθ, hwθ, hqθ⟩ := hframe₂.exists_hasValue θ
  obtain ⟨py, wy, qy, hpy, hwy, hqy⟩ := hframe₃.exists_hasValue y
  rw [hwx] at hqx
  rw [hwθ] at hqθ
  rw [hwy] at hqy
  have deg : ∀ {E : PointedDiagram} {z : E.Generator} {r : ℚ}
      (_ : IsTetherAction (GradingModel.Symmetry.readingHom (Ms E.d E.d_pos))
        GradingModel.Symmetry.tetherVector GradingModel.Symmetry.symmetryNumber)
      (_ : (Ms E.d E.d_pos).HasRoundDisc), IsTorsionAt E z → HasDegree Ms E z r →
      modelDegree Ms E z = r := fun hA' hr' ht h =>
    modelDegree_eq h fun q' h' => HasDegree.unique hA' hr' ht h' h
  rw [deg (E := withCircles ha hc hac) hA hround hy ⟨e, _, py, hframe₃, hpy, hqy⟩,
    deg (E := withCircles ha hb hab) hA hround hx ⟨e, _, px, hframe₁, hpx, hqx⟩,
    deg (E := withCircles hb hc hbc) hA hround hθ ⟨_, _, pθ, hframe₂, hpθ, hqθ⟩]
  -- the triple is read in the model
  have hdet : ∀ r, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e r : ℂ →L[ℝ] ℂ).det :=
    fun r => he r (mem_univ r)
  have hback : ∀ {f : Fin D.d → Circle → M.Surface} {g : Fin D.d → Circle → D.Surface},
      (∀ i, range (e ∘ f i) = range (g i)) → ∀ i, e.symm '' range (g i) = range (f i) :=
    fun h i => by
      rw [← h i, range_comp, image_image]
      simp
  have hα : MapsTo (symmetricMap e.symm) (torus (range ∘ a)) (torus (range ∘ M.circle)) :=
    mapsTo_symmetricMap e.symm fun i => (hback hea i).subset
  have hβ : MapsTo (symmetricMap e.symm) (torus (range ∘ b)) (torus (range ∘ M.movedCircle s)) :=
    mapsTo_symmetricMap e.symm fun i => (hback heb i).subset
  have hγ : MapsTo (symmetricMap e.symm) (torus (range ∘ c))
      (torus (range ∘ M.movedCircle (u.trans s))) :=
    mapsTo_symmetricMap e.symm fun i => (hback hec i).subset
  rw [← hez] at hT hF hq hσ
  have hpull : ∀ {X Y V : SymmetricProductSpace D.Surface D.d}
      {ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) X Y V}
      {F' : ℤ}, HasShiftedIndex (e M.base) ψ' F' →
      HasShiftedIndex M.base (mapTriangleClass (symmetricMap e.symm) hα hβ hγ ψ') F' :=
    fun h' => hgen.hasShiftedIndex_pull e he hT hea heb hec h'
  have hM : IsPointedTriple M.circle (M.movedCircle s) (M.movedCircle (u.trans s))
      (e.symm (e M.base)) := by
    rw [e.symm_apply_apply]
    exact hgen.isPointedTriple
  have hdet' := BP.det_mfderiv_symm_pos e hdet
  have hq' := hasTriangleChernSquare_carried hdet' hT hM (hback hea) (hback heb) (hback hec)
    (hα := hα) (hβ := hβ) (hγ := hγ) (fun ψ₀ F₀ h₀ => by
      rw [e.symm_apply_apply]
      exact hpull h₀) hq
  have hσ' := isTripleSignature_carried hdet' hT hM (hback hea) (hback heb) (hback hec) hσ
  rw [e.symm_apply_apply] at hq' hσ'
  have hmk : ∀ {X : SymmetricProductSpace D.Surface D.d} {p : Fin D.d → M.Surface},
      SymmetricProductSpace.mk (e ∘ p) = X → symmetricMap e.symm X = SymmetricProductSpace.mk p :=
    fun {X p} h' => by
      rw [← h', symmetricMap_mk]
      simp
  have hmid : symmetricMap e.symm θ.1 = SymmetricProductSpace.mk (s ∘ pθ) :=
    hmk (p := s ∘ pθ) hpθ
  have key := GradingModel.HasValue.triangle_of_eq D.d_pos hgen hmid (hpull hF) hq' hσ'
    ((hmk hpx).symm ▸ hqx) hqθ ((hmk hpy).symm ▸ hqy)
    ((hmk hpx).symm ▸ hframe₁.isCentredAt hpx hx) (hframe₂.isCentredAt hpθ hθ)
    ((hmk hpy).symm ▸ hframe₃.isCentredAt hpy hy)
  linear_combination -key

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
