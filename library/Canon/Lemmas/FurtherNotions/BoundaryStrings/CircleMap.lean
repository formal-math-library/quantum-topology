/-
Maps from the region that a lattice fills to the circle.
-/
import Canon.Lemmas.FurtherNotions.BoundaryStrings.EdgeCocycle
import Canon.Lemmas.FurtherNotions.BoundaryStrings.KeptBoundary
import Canon.Lemmas.FurtherNotions.BoundaryStrings.Region

/-!
# Maps from the region that a lattice fills to the circle

Each integral cocycle of a lattice is given by a map from the region that the lattice fills to the
circle: along each edge the map turns as often as the cocycle says.

The map is the exponential of a function that is affine on each tetrahedron of the lattice. Its
values at the centre of a three-cell are found with a chart round this centre: the tetrahedra round
it form a cone over a surface, on which each map to the circle has a logarithm.

## Main definitions

* `FurtherNotions.BoundaryStrings.affineAngle`: affine functions on a simplex with integral values at
  its vertices, in full turns.

## Main results

* `FurtherNotions.BoundaryStrings.isTopologicalManifold_region`: the region that a lattice fills is a
  three-manifold.
* `FurtherNotions.BoundaryStrings.exists_circleMap_of_cocycle`: each integral cocycle is given by a map
  to the circle.
-/

open LatticeConjectures SimplexGluing Topology Set FurtherTheorems.WalkerWang TopManifold

namespace FurtherNotions.BoundaryStrings

/-! ### Affine functions on simplices -/

section Simplex

variable {ι : Type*} [Fintype ι]

/-- The angle at a point of a simplex with given angles at its vertices, in full turns. -/
noncomputable def affineAngle (a : ι → ℤ) (t : stdSimplex ℝ ι) : ℝ :=
  (∑ i, t.1 i * a i) * (2 * Real.pi)

/-- The angle is continuous. -/
theorem continuous_affineAngle (a : ι → ℤ) : Continuous (affineAngle a) :=
  (continuous_finsetSum _ fun i _ =>
    (continuous_simplexCoord i).mul continuous_const).mul continuous_const

/-- The angle at a vertex. -/
theorem affineAngle_single [DecidableEq ι] (a : ι → ℤ) (i : ι) :
    affineAngle a ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩ = a i * (2 * Real.pi) := by
  simp [affineAngle, Pi.single_apply]

/-- If the angles at the vertices of a face differ by one integer, the angles on this face agree up
to full turns. -/
theorem exp_affineAngle_eq {a b : ι → ℤ} {n : ℤ} {t : stdSimplex ℝ ι}
    (h : ∀ i, t.1 i ≠ 0 → b i = a i + n) :
    Circle.exp (affineAngle b t) = Circle.exp (affineAngle a t) := by
  have hsum : ∑ i, t.1 i * b i = ∑ i, t.1 i * a i + n := by
    rw [← one_mul (n : ℝ), ← show ∑ i, t.1 i = 1 from t.2.2, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : t.1 i = 0
    · simp [hi]
    · rw [h i hi, Int.cast_add, mul_add]
  exact Circle.exp_eq_exp.2 ⟨n, by rw [affineAngle, affineAngle, hsum, add_mul]⟩

end Simplex

/-! ### Glued tetrahedra -/

section Gluing

variable {Φ : Type*} {c : Fin 4 → Φ → Φ} {O : Set Φ}

/-- Integers at the vertices of glued tetrahedra, which on each common triangle differ by one
integer, are the angles of a map to the circle, in full turns. -/
theorem exists_circleMap [Finite Φ] (hO : ∀ i ≠ 3, ∀ f, c i f ∈ O ↔ f ∈ O) {a : Φ → Fin 4 → ℤ}
    (ha : ∀ k f, ∃ n, ∀ i ≠ k, (i = 3 → f ∉ O) → a (c k f) i = a f i + n) :
    ∃ g : C(keptPart c O, Circle), ∀ f t (h : mk c f t ∈ keptPart c O),
      g ⟨mk c f t, h⟩ = Circle.exp (affineAngle (a f) t) := by
  classical
  have key : ∀ f f' t, mk c f t ∈ keptPart c O → mk c f t = mk c f' t →
      Circle.exp (affineAngle (a f') t) = Circle.exp (affineAngle (a f) t) := by
    intro f f' t hf h
    have h' := changeSetoid_induction c (fun f => if f ∈ O → t.1 3 = 0 then
      Circle.exp (affineAngle (a f) t) else 1) (fun k (hk : t.1 k = 0) f => ?_)
      ((mk_eq_iff c _ _ _ _).1 h).2
    · exact (((if_pos ((mk_mem_keptPart_iff hO f t).1 hf)).symm.trans h').trans
        (if_pos ((mk_mem_keptPart_iff hO f' t).1 (h ▸ hf)))).symm
    · refine if_ctx_congr ?_ (fun hf => ?_) fun _ => rfl
      · by_cases h3 : t.1 3 = 0
        · simp [h3]
        · rw [hO k fun e => h3 (e ▸ hk)]
      · obtain ⟨n, hn⟩ := ha k f
        exact exp_affineAngle_eq fun i hi => hn i (fun e => hi (e ▸ hk)) fun e hfO =>
          hi (e ▸ hf hfO)
  choose f t hft using fun y : keptPart c O => exists_mk_eq c y.1
  have hg : ∀ f' t' (h : mk c f' t' ∈ keptPart c O),
      Circle.exp (affineAngle (a (f ⟨mk c f' t', h⟩)) (t ⟨mk c f' t', h⟩)) =
        Circle.exp (affineAngle (a f') t') := fun f' t' h => by
    have hy := hft ⟨mk c f' t', h⟩
    have ht := ((mk_eq_iff c _ _ _ _).1 hy).1
    generalize t ⟨mk c f' t', h⟩ = t'' at hy ht ⊢
    obtain rfl := ht
    exact key _ _ _ h hy.symm
  refine ⟨⟨fun y => Circle.exp (affineAngle (a (f y)) (t y)), ?_⟩, hg⟩
  refine continuous_iff_isClosed.2 fun A hA => isClosed_induced_iff.2 ⟨⋃ f', mk c f' ''
    (mk c f' ⁻¹' keptPart c O ∩ (fun t => Circle.exp (affineAngle (a f') t)) ⁻¹' A), ?_, ?_⟩
  · exact isClosed_iUnion_of_finite fun f' => ((((isClosed_keptPart c O).preimage
      (continuous_mk c f')).inter (hA.preimage (Circle.exp.continuous.comp
        (continuous_affineAngle _)))).isCompact.image (continuous_mk c f')).isClosed
  · ext ⟨y, hy⟩
    obtain ⟨f', t', rfl⟩ := exists_mk_eq c y
    simp only [mem_preimage, mem_iUnion, mem_image, mem_inter_iff, hg]
    constructor
    · rintro ⟨f'', t'', ⟨h, hA⟩, e⟩
      obtain rfl := ((mk_eq_iff c _ _ _ _).1 e).1
      rwa [key _ _ _ h e]
    · exact fun h => ⟨f', t', ⟨hy, h⟩, rfl⟩

/-- Integers at the vertices of the triangles round a last vertex, which on common edges differ by
one integer, extend to this vertex if every circle map of these triangles has a logarithm. -/
theorem exists_centre_integer {b : Φ → Fin 3 → ℤ} {n : Fin 3 → Φ → ℤ}
    (hb : ∀ k f, ∀ i ≠ k, b (c k.castSucc f) i = b f i + n k f)
    {K : Quotient (changeSetoid c {i | i ≠ 3})}
    (hK : ∀ φ : C(Link c K, Circle), Bruschlinsky.IsNull φ) :
    ∃ m : Φ → ℤ, ∀ f, Quotient.mk _ f = K → ∀ k : Fin 3, m (c k.castSucc f) = m f + n k f := by
  classical
  let φ : C(Link c K, Circle) :=
    ⟨Quot.lift (fun x => Circle.exp (affineAngle (b x.1.1) x.2)) (by
      rintro ⟨f, t⟩ ⟨f', t'⟩ ⟨k, rfl, rfl, hk⟩
      exact (exp_affineAngle_eq fun i hi => hb k f.1 i fun e => hi (e ▸ hk)).symm),
    continuous_quot_lift _ (continuous_sigma fun f =>
      Circle.exp.continuous.comp (continuous_affineAngle (b f.1)))⟩
  obtain ⟨F, hF⟩ := hK φ
  -- on each triangle the logarithm is the angle up to full turns
  have hm : ∀ f : ClassFlag c {i | i ≠ 3} K, ∃ m : ℤ, ∀ t,
      affineAngle (b f.1) t = F (mk _ f t) + m * (2 * Real.pi) := fun f =>
    Circle.exists_int_of_exp_eq (continuous_affineAngle _) (F.continuous.comp (continuous_mk _ f))
      fun t => hF (mk _ f t)
  choose m hm using hm
  refine ⟨fun f => if h : Quotient.mk _ f = K then m ⟨f, h⟩ else 0, fun f hf k => ?_⟩
  have hf' : Quotient.mk (changeSetoid c {i | i ≠ 3}) (c k.castSucc f) = K :=
    (Quotient.sound (changeSetoid_change c (castSucc_ne_three k) f)).symm.trans hf
  dsimp only
  rw [dif_pos hf, dif_pos hf']
  obtain ⟨i, hi⟩ := exists_ne k
  have h1 := hm ⟨f, hf⟩ ⟨_, single_mem_stdSimplex ℝ i⟩
  have h2 := hm ⟨_, hf'⟩ ⟨_, single_mem_stdSimplex ℝ i⟩
  have h3 : mk (classChange c {i | i ≠ 3} K Fin.castSucc castSucc_ne_three) ⟨f, hf⟩
      ⟨_, single_mem_stdSimplex ℝ i⟩ = mk _ ⟨_, hf'⟩ ⟨_, single_mem_stdSimplex ℝ i⟩ :=
    Quot.sound ⟨k, rfl, rfl, Pi.single_eq_of_ne hi.symm 1⟩
  rw [affineAngle_single] at h1 h2
  rw [← h3, hb k f i hi] at h2
  have h4 : ((b f i + n k f : ℤ) : ℝ) * (2 * Real.pi) - b f i * (2 * Real.pi) =
    m ⟨_, hf'⟩ * (2 * Real.pi) - m ⟨f, hf⟩ * (2 * Real.pi) := by linarith
  rw [← sub_mul, ← sub_mul] at h4
  have h5 := mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h4
  push_cast at h5
  have h6 : (m ⟨_, hf'⟩ : ℝ) = m ⟨f, hf⟩ + n k f := by linarith
  exact_mod_cast h6

end Gluing

/-! ### Lattices -/

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {X : Type*} [TopologicalSpace X] (S : LatticeIn L X)

/-- The region that a lattice fills is a three-manifold. -/
theorem isTopologicalManifold_region : IsTopologicalManifold 3 (region L S.outside) := by
  have : CompactSpace (Space L.change) := Quot.compactSpace
  have hclosed : IsClosed (region L S.outside) :=
    isClosed_keptPart L.change {f | flagCell L f ∈ S.outside}
  have := isCompact_iff_compactSpace.1 hclosed.isCompact
  obtain ⟨S', -⟩ := exists_latticeIn_region S
  obtain ⟨_⟩ := S'.isManifold
  exact isTopologicalManifold_of_compactSpace fun x =>
    ⟨_, mem_chart_source (EuclideanHalfSpace 3) x⟩

/-- There is a chart round the centre of each three-cell that does not face the outside. -/
theorem exists_chart_centre {f : L.Flag} (hf : flagCell L f ∉ S.outside)
    {t : stdSimplex ℝ (Fin 4)} (ht : t.1 3 = 1) :
    ∃ b : EuclideanSpace ℝ (Fin 3) → L.cellulatedSpace,
      IsOpenEmbedding b ∧ L.toCellulatedSpace f t ∈ range b := by
  let O : Set L.Flag := {f | flagCell L f ∈ S.outside}
  have hO : ∀ i ≠ 3, ∀ f, L.change i f ∈ O ↔ f ∈ O := fun i hi f =>
    iff_of_eq (congrArg (· ∈ S.outside) (flagCell_change L hi f))
  have hout : ∀ g ∈ O, ∀ u, mk L.change g u ≠ mk L.change f t := fun g hg u h => by
    obtain ⟨rfl, hgf⟩ := (mk_eq_iff _ _ _ _ _).1 h
    exact hf ((mem_iff_of_changeSetoid hO (fun h3 => one_ne_zero (ht.symm.trans h3)) hgf).1 hg)
  -- the tetrahedra that are left out form a closed set
  let U : Set L.cellulatedSpace := (⋃ f ∈ O, range (mk L.change f))ᶜ
  have hU : IsOpen U := ((toFinite _).isClosed_biUnion fun f _ =>
    (isCompact_range (continuous_mk L.change f)).isClosed).isOpen_compl
  have hUR : U ⊆ region L S.outside := fun z hz => by
    obtain ⟨f, t, rfl⟩ := exists_mk_eq L.change z
    exact ⟨f, t, rfl, fun hf => (hz (mem_iUnion₂.2 ⟨f, hf, mem_range_self t⟩)).elim⟩
  have hy : L.toCellulatedSpace f t ∈ U := fun h => by
    obtain ⟨g, hg, u, hu⟩ := mem_iUnion₂.1 h
    exact hout g hg u hu
  have hR := isTopologicalManifold_region S
  have hj : IsOpenEmbedding (inclusion hUR) := .inclusion hUR (hU.preimage continuous_subtype_val)
  have hn : (⟨_, hy⟩ : U) ∉ boundary 3 U := fun h => by
    obtain ⟨g, hg, u, -, hu⟩ := (mem_boundary_keptPart_iff L S.hasPassage hO hR _).1
      ((mem_boundary_iff_of_isOpenEmbedding hj _).2 h)
    exact hout g hg u hu.symm
  rcases (hR.of_isOpenEmbedding hj).exists_chart ⟨_, hy⟩ with ⟨Φ, hΦ⟩ | h
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source hΦ)
    let e := (OpenPartialHomeomorph.univBall (Φ ⟨_, hy⟩) r).trans Φ.symm
    have he : e.source = univ := eq_univ_of_forall fun v => ⟨by simp, hsub (by
      rw [← OpenPartialHomeomorph.univBall_target _ hr]
      exact OpenPartialHomeomorph.map_source _ (by simp))⟩
    exact ⟨_, hU.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding he), 0,
      by simp [e, Φ.left_inv hΦ]⟩
  · exact absurd h hn

variable {S} in
/-- **Circle maps from cocycles.** A function of the directed edges that vanishes on the boundary of
each two-cell says how often some map from the region to the circle turns along the edges. -/
theorem exists_circleMap_of_cocycle {w : D → ℤ} (hw : ∀ p, ∑ d, w d * edgeChain (L.loop p) d = 0) :
    ∃ g : C(region L S.outside, Circle), ∀ f t (h : L.toCellulatedSpace f t ∈ region L S.outside),
      t.1 2 = 0 → t.1 3 = 0 → g ⟨_, h⟩ = Circle.exp (t.1 1 * w f.1.1.1 * (2 * Real.pi)) := by
  classical
  obtain ⟨β, h0, h1, h3⟩ := forall_sum_loop_eq_zero_iff.1 hw
  let b : L.Flag → Fin 3 → ℤ := fun f => ![0, w f.1.1.1, -β f]
  let n : Fin 3 → L.Flag → ℤ := fun k f => if k = 0 then -edgeStep w f.1.1 else 0
  have hb : ∀ k f, ∀ i ≠ k, b (L.change k.castSucc f) i = b f i + n k f := by
    intro k f i hi
    fin_cases k
    · change b (L.change 0 f) i = b f i + -edgeStep w f.1.1
      fin_cases i
      · exact absurd rfl hi
      · change w (L.change 0 f).1.1.1 = w f.1.1.1 + -edgeStep w f.1.1
        rw [show (L.change 0 f).1.1.1 = Γ.flip f.1.1.1 from L.dart_otherEnd f, edgeStep,
          if_neg (by simp [f.1.2])]
        ring
      · change -β (L.change 0 f) = -β f + -edgeStep w f.1.1
        rw [h0]
        ring
    · change b (L.change 1 f) i = b f i + 0
      rw [add_zero]
      fin_cases i
      · rfl
      · exact absurd rfl hi
      · exact congrArg Neg.neg (h1 f)
    · change b (L.change 2 f) i = b f i + 0
      rw [add_zero]
      fin_cases i
      · rfl
      · exact congrArg w (L.dart_change (i := 2) (by simp) f)
      · exact absurd rfl hi
  have hK : ∀ K : Quotient (changeSetoid L.change {i | i ≠ 3}), ∃ m : L.Flag → ℤ,
      ∀ f, Quotient.mk _ f = K → flagCell L f ∉ S.outside →
        ∀ k : Fin 3, m (L.change k.castSucc f) = m f + n k f := by
    intro K
    by_cases h : ∃ f, Quotient.mk _ f = K ∧ flagCell L f ∉ S.outside
    · obtain ⟨f₀, hf₀, hf⟩ := h
      have ht : (⟨Pi.single 3 1, single_mem_stdSimplex ℝ 3⟩ : stdSimplex ℝ (Fin 4)).1 3 = 1 :=
        Pi.single_eq_same (M := fun _ => ℝ) 3 1
      obtain ⟨e, he, hmem⟩ := exists_chart_centre S hf ht
      obtain ⟨m, hm⟩ := exists_centre_integer hb fun φ : C(Link L.change K, Circle) =>
        Checks.CellulationManifold.isNull_of_chart φ he hf₀ ht hmem
      exact ⟨m, fun f hf _ => hm f hf⟩
    · exact ⟨0, fun f hf hf' => absurd ⟨f, hf, hf'⟩ h⟩
  choose m hm using hK
  let a : L.Flag → Fin 4 → ℤ := fun f => Fin.snoc (b f) (m (Quotient.mk _ f) f)
  have ha : ∀ k f, ∃ n, ∀ i ≠ k, (i = 3 → f ∉ {f | flagCell L f ∈ S.outside}) →
      a (L.change k f) i = a f i + n := by
    intro k f
    refine Fin.lastCases ?_ (fun k => ?_) k
    · refine ⟨0, fun i hi _ => ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      simp only [a, Fin.snoc_castSucc, add_zero]
      exact congrArg (fun z => ![0, w f.1.1.1, -z] j) (h3 f)
    · refine ⟨n k f, fun i hi hf => ?_⟩
      induction i using Fin.lastCases with
      | last =>
        simp only [a, Fin.snoc_last]
        rw [← hm _ f rfl (hf rfl) k]
        refine congrArg (m · _) ?_
        exact (Quotient.sound (changeSetoid_change L.change (castSucc_ne_three k) f)).symm
      | cast j =>
        simp only [a, Fin.snoc_castSucc]
        exact hb k f j fun e => hi (congrArg _ e)
  obtain ⟨g, hg⟩ := exists_circleMap (c := L.change) (O := {f | flagCell L f ∈ S.outside})
    (fun i hi f => iff_of_eq (congrArg (· ∈ S.outside) (flagCell_change L hi f))) ha
  refine ⟨g, fun f t h h2 h3 => (hg f t h).trans (congrArg Circle.exp ?_)⟩
  rw [affineAngle, Fin.sum_univ_four, h2, h3]
  simp [a, b]

end FurtherNotions.BoundaryStrings
