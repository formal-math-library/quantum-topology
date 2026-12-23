/-
The foams that put the loop of a standard curl in and take it out.
-/
import Canon.Lemmas.FoamCategories.Lasagna.PolygonSlab
import Canon.Lemmas.FoamCategories.Reidemeister.DottedFoams
import Canon.Lemmas.FoamCategories.Reidemeister.InsideCurl
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstCurlMaps

/-!
# The foams at the loop of a standard curl

Where a diagram has the standard curl in the disc and another, the same outside, the standard
strand, the resolutions that smooth the curl differ by a step round a convex pentagon in the disc.
So dots on its membrane and on the wall over the strand give foams that are one piece in the disc,
whatever lies outside, and walls outside, with the matrices of the step round the circle times
powers of the variable of the strand.

* `FoamCat.StandardCurl.isPolygonStep_loop`: the step round the pentagon.
* `FoamCat.StandardCurl.cupTerm`, `FoamCat.StandardCurl.capTerm`: the pieces.
* `FoamCat.StandardCurl.exists_cupFoam`, `FoamCat.StandardCurl.exists_capFoam`: the foams.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.Triangulation LinkPoly.FoamEvaluation
  MvPolynomial

namespace FoamCat

/-- A cycle step for equal lengths and equal points is the same. -/
theorem isCycleStep_cast {n n' : ℕ} [NeZero n] [NeZero n'] {Γ Γ' : PlaneWeb} {m : ℕ}
    {P : Fin n → ℝ × ℝ} {P' : Fin n' → ℝ × ℝ} {left : Bool} (e : n = n')
    (hP : ∀ j, P j = P' (Fin.cast e j)) (h : IsCycleStep Γ Γ' m P' left) :
    IsCycleStep Γ Γ' m P left := by
  subst e
  obtain rfl : P = P' := funext hP
  exact h

/-- A step round a convex polygon, in either direction, has the colour matrix of the step round
the same cycle numbered by an equal length. -/
theorem colourMatrix_polygonStep_cast {n n' N : ℕ} [NeZero n] [NeZero n'] {Γ Γ' : PlaneWeb}
    {m : ℕ} {P : Fin n → ℝ × ℝ} {P' : Fin n' → ℝ × ℝ} {C : ℝ × ℝ} {left : Bool} (e : n = n')
    (hP : ∀ j, P j = P' (Fin.cast e j)) (h : IsPolygonStep Γ Γ' m P C)
    (h' : IsCycleStep Γ Γ' m P' left)
    (ex : HasExits Γ Γ' P' ∧ HasExits Γ' Γ (P' ∘ Fin.rev))
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) :
    SlabFoam.colourMatrix N (FoamBetween.polygonStep h D).toSlab =
        SlabFoam.colourMatrix N (h'.slab D) ∧
      SlabFoam.colourMatrix N (FoamBetween.polygonStep h.symm D).toSlab =
        SlabFoam.colourMatrix N (h'.symm.slab D) := by
  subst e
  obtain rfl : P = P' := funext hP
  exact ⟨colourMatrix_polygonStep h h' D ex.1, colourMatrix_polygonStep h.symm h'.symm D ex.2⟩

/-- A diagram is the same as itself inside. -/
theorem sameInside_refl (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) : SameInside D D U m m :=
  ⟨rfl, rfl, fun c c' _ h => by
    obtain rfl : c = c' := Fin.ext (Nat.add_right_cancel h)
    exact ⟨rfl, rfl, rfl, rfl⟩⟩

namespace StandardCurl

/-- The corners of the loop in the plane. -/
noncomputable def corners : Fin 5 → ℝ × ℝ := fun j => intPoint (pentagon j)

/-- The centre of the membrane of the loop. -/
noncomputable def centre : ℝ × ℝ := intPoint (0, 2)

/-- The place of the dots of the strand: the middle of its first piece in the disc. -/
noncomputable def strandDot : ℝ × ℝ := (7 / 2, 1 / 2)

/-- The loop is a convex pentagon about the centre, turning left. -/
theorem isConvexFan_corners : IsConvexFan corners centre 1 := by
  refine ⟨fun j => ?_, fun j k => ?_, intPoint_injective.comp (by decide)⟩
  · fin_cases j <;> simp [corners, centre, pentagon, intPoint, det2] <;> norm_num
  · fin_cases j <;> fin_cases k <;> simp [corners, pentagon, intPoint, det2] <;> norm_num

/-- The pentagon is interior to the disc and left of the strand. -/
theorem hull_corners_subset :
    convexHull ℝ (Set.range corners) ⊆ interior disc ∩ {x | x.1 ≤ 1} := by
  refine convexHull_min ?_ ((strictConvex_roundDisc _ _).convex.interior.inter
    (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear 1))
  rintro _ ⟨j, rfl⟩
  constructor
  · refine lt_mem_interior ?_
    fin_cases j <;> simp [corners, pentagon, intPoint] <;> norm_num
  · fin_cases j <;> simp [corners, pentagon, intPoint]

/-- The centre is interior. -/
theorem centre_mem : centre ∈ interior disc :=
  lt_mem_interior (by simp [centre, intPoint]; norm_num)

/-- So is the place of the dots of the strand. -/
theorem strandDot_mem : strandDot ∈ interior disc :=
  lt_mem_interior (by simp [strandDot]; norm_num)

/-- `i` dots on the membrane and `j` on the strand at height `z`. -/
noncomputable def curlDots (i j : ℕ) (z : ℝ) : List (((ℝ × ℝ) × ℝ) × ℕ) :=
  List.ofFn (Fin.append (fun _ : Fin i => ((centre, (1 / 2 : ℝ)), 1))
    fun _ : Fin j => ((strandDot, z), 1))

section Dots

variable {Γ Γ' : PlaneWeb} {P : Fin 5 → ℝ × ℝ} (h : IsPolygonStep Γ Γ' 1 P centre)
  {N : ℕ}

/-- **Dots on the membrane and on one wall.**  The foam has the dots and the colour matrix of the
step with dots on the membrane times a power of the variable of the wall. -/
theorem exists_dotted_polygonStep (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ') (i j : ℕ) (z : ℝ)
    (wall : Facet (polygonVertex Γ Γ' P centre))
    (hwall : (strandDot, z) ∈ foamSupport (FoamBetween.polygonStep h (dotPower i)) ∧
      ∀ t, (strandDot, z) ∈ convexHull ℝ (Set.range (polygonVertex Γ Γ' P centre t)) →
        h.foam.facet t = wall)
    (pig : (Fin Γ.numEdges → Finset (Fin N)) → (Fin Γ'.numEdges → Finset (Fin N)) →
      Finset (Fin N))
    (hpig : ∀ c : Colouring N h.foam,
      pig ((FoamBetween.polygonStep h (dotPower i)).bottomPigments c)
        ((FoamBetween.polygonStep h (dotPower i)).topPigments c) = c.1 wall) :
    ∃ W : FoamBetween Γ Γ', IsPolygonShaped W P centre 1 ∧
      HasDots W (curlDots i j z) ∧ ∀ γ γ', SlabFoam.colourMatrix N W.toSlab γ γ' =
        algebraMap (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ) ((∑ a ∈ pig γ γ', X a) ^ j) *
          SlabFoam.colourMatrix N (FoamBetween.polygonStep h (dotPower i)).toSlab γ γ' := by
  classical
  have hlen : (curlDots i j z).length = i + j := List.length_ofFn
  set W₀ := FoamBetween.polygonStep h (dotPower i)
  let site : Fin (curlDots i j z).length → Facet W₀.vertex := fun k =>
    Fin.append (fun _ : Fin i => h.membraneFacet) (fun _ : Fin j => wall) (Fin.cast hlen k)
  have get : ∀ k : Fin (curlDots i j z).length, (curlDots i j z)[k] =
      Fin.append (fun _ : Fin i => ((centre, (1 / 2 : ℝ)), 1))
        (fun _ : Fin j => ((strandDot, z), 1)) (Fin.cast hlen k) := fun k =>
    List.getElem_ofFn (f := Fin.append (fun _ : Fin i => ((centre, (1 / 2 : ℝ)), 1))
      fun _ : Fin j => ((strandDot, z), 1)) (Nat.lt_of_lt_of_eq k.2 List.length_ofFn |>
        fun q => Nat.lt_of_lt_of_eq q List.length_ofFn.symm)
  refine ⟨dotted W₀ (curlDots i j z) site, ⟨⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩⟩,
    hasDots_dotted W₀ _ site fun k => ?_, colourMatrix_dotted W₀ _ site (fun k => ?_) hΓ hΓ'
      (fun γ γ' => (∑ a ∈ pig γ γ', X a) ^ j) fun c => ?_⟩
  · rw [get]
    simp only [site]
    generalize Fin.cast hlen k = k'
    induction k' using Fin.addCases with
    | left a =>
      rw [Fin.append_left]
      exact ⟨(centre_dot h (dotPower i)).1, fun t ht =>
        ((centre_dot h (dotPower i)).2 t ht).trans
          (Fin.append_left (fun _ : Fin i => h.membraneFacet) (fun _ : Fin j => wall) a).symm⟩
    | right a =>
      rw [Fin.append_right]
      exact ⟨hwall.1, fun t ht => (hwall.2 t ht).trans
        (Fin.append_right (fun _ : Fin i => h.membraneFacet) (fun _ : Fin j => wall) a).symm⟩
  · rw [get]
    generalize Fin.cast hlen k = k'
    induction k' using Fin.addCases <;> simp
  · rw [hpig c, show W₀.numerator c = _ from h.numerator_polygonStep (dotPower i) c,
      rename_dotPower]
    have key : ∀ {α : Type} (p q : α) (F : α → MvPolynomial (Fin N) ℤ),
        ∏ k : Fin (curlDots i j z).length,
          F (Fin.append (fun _ : Fin i => p) (fun _ : Fin j => q) (Fin.cast hlen k)) =
            F p ^ i * F q ^ j := by
      intro α p q F
      refine ((finCongr hlen).prod_comp fun k =>
        F (Fin.append (fun _ : Fin i => p) (fun _ : Fin j => q) k)).trans ?_
      simp [Fin.prod_univ_add]
    refine (key h.membraneFacet wall fun t => ∑ a ∈ c.1 t, X a).trans ?_
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (h.card_membrane c)
    have hmem := Finset.mem_singleton.1
      (ha.le (Finset.orderEmbOfFin_mem (c.1 h.membraneFacet) (h.card_membrane c) 0))
    rw [hmem, mul_comm]
    congr 2
    rw [ha, Finset.sum_singleton]

end Dots

/-- The states of the standard strand and of the smoothed standard curl. -/
theorem agrees_zero (pos : Bool)
    (S : CurlStraightening strand (curl pos)
      (crossingIndex (sameInside_refl (curl pos) disc 0)) true) :
    S.Agrees 0 0 0 :=
  ⟨fun _ => rfl, rfl⟩

section Loop

variable {E E' : DrawnDiagram} {m : ℕ} {pos : Bool} (hA : AgreeOutside E E' disc m)
  (hs : SameInside strand E disc 0 m) (hs' : SameInside (curl pos) E' disc 0 m)
  (S : CurlStraightening E E' (crossingIndex hs') true) {r : E.State} {R : E'.State}
  (h : S.Agrees r R 0)

include hA hs' in
/-- The corners of the pentagon are the points round the circle. -/
theorem exists_corners : ∃ e : 5 = (E'.bigonSide true false (crossingIndex hs')
      (crossingIndex hs')).length,
    ∀ j, corners j = E'.loopCycle (crossingIndex hs') true (Fin.cast e j) := by
  obtain ⟨hn, -⟩ := exists_crossing hs'
  obtain ⟨a, b, hat, -, hbt, -, -, hside⟩ := exists_loop hA hs'
  refine ⟨(congrArg List.length hside).symm, fun j => ?_⟩
  unfold DrawnDiagram.loopCycle
  rw [List.get_of_eq hside]
  fin_cases j <;> simp [corners, pentagon, DrawnDiagram.pieceTail, hn, hat, hbt, nodePoints,
    ladderSource]

include hA hs' in
/-- The arc round the loop comes back to the crossing. -/
theorem arcEnd_loop : E'.arcEnd (crossingIndex hs', !true) = (crossingIndex hs', true) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := exists_loop hA hs'
  exact h

include hA hs' h in
/-- **The step round the pentagon.** -/
theorem isPolygonStep_loop :
    IsPolygonStep (E.resolution r) (E'.resolution R) 1 corners centre := by
  have hD' : ∀ x, E'.colour x = 1 := hA.2.2.2.2.1
  obtain ⟨e, he⟩ := exists_corners hA hs'
  have hstep := isCycleStep_cast e he (S.isCycleStep_loop hD' h (arcEnd_loop hA hs') true)
  refine ⟨hstep.pos, ⟨1, isConvexFan_corners⟩, hstep.step, hstep.meet, fun x => ?_, hstep.valence⟩
  obtain ⟨y, hy, hyt, hyh⟩ : ∃ y, E'.pieceThickness R y ≠ 0 ∧
      unionTail (E.resolution r) (E'.resolution R) x = E'.pieceTail y ∧
        unionHead (E.resolution r) (E'.resolution R) x = E'.pieceHead y := by
    rcases x with i | i
    exacts [⟨_, S.thickness_piece_ne_zero hD' h (E.pieceThickness_pieceAt r i),
      (S.tail_piece _).symm, (S.head_piece _).symm⟩,
      ⟨_, E'.pieceThickness_pieceAt R i, rfl, rfl⟩]
  rw [hyt, hyh]
  obtain ⟨hn, -⟩ := exists_crossing hs'
  obtain ⟨a, b, hat, hah, hbt, hbh, -, hside⟩ := exists_loop hA hs'
  set c := crossingIndex hs'
  by_cases hmem : y ∈ E'.bigonSide true false c c
  · refine .inl ?_
    rw [hside] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [pieceTail, pieceHead, hn, corners, pentagon, nodePoints, ladderSource,
        ladderTarget]⟩
    · exact ⟨1, by simp [pieceTail, pieceHead, hat, hah, corners, pentagon]⟩
    · exact ⟨2, by simp [pieceTail, pieceHead, hbt, hbh, corners, pentagon]⟩
    · exact ⟨3, by simp [pieceTail, pieceHead, hn, corners, pentagon, nodePoints, ladderSource,
        ladderTarget]⟩
    · exact ⟨4, by simp [pieceTail, pieceHead, hn, corners, pentagon, nodePoints, ladderSource,
        ladderTarget]⟩
  refine .inr fun z hz => ?_
  exfalso
  obtain ⟨hzi, hz1⟩ := hull_corners_subset hz.1
  rw [hside] at hmem
  rcases y with f | ⟨d, k⟩
  · rcases hA.2.2.2.2.2.2.1.2.1 f with hf | hf
    · obtain ⟨(f₀ : Fin 6), hf₀, ht, -⟩ :=
        exists_inDisc_of_sameInside (sameInside_symm hs') hf
      have h4 := (inDisc_curl pos f₀).1 hf₀
      have hplain := E'.isPlain_of_present R hy
      have hte : ∀ {g}, E'.tail g = E'.tail f → f = g := fun q => (E'.tail_injective q).symm
      fin_cases f₀
      · obtain rfl := hte (g := E'.rightStrand c) (by
          show E'.node c 1 = _
          rw [hn, ht]; rfl)
        exact E'.not_isPlain_strand (c, false) hplain
      · obtain rfl := hte (g := a) (by rw [hat, ht]; rfl)
        simp at hmem
      · obtain rfl := hte (g := b) (by rw [hbt, ht]; rfl)
        simp at hmem
      · obtain rfl := hte (g := E'.leftStrand c) (by
          show E'.node c 0 = _
          rw [hn, ht]; rfl)
        exact E'.not_isPlain_strand (c, true) hplain
      · simp at h4
      · simp at h4
    · exact Set.eq_empty_iff_forall_notMem.1 hf z ⟨hz.2, hzi⟩
  · by_cases hd : d = c
    · subst hd
      rw [pieceThickness_ladder (fun e => hD' e), h.2] at hy
      have hk : k = 1 ∨ k = 3 ∨ k = 6 := by
        revert hy hmem
        fin_cases k <;> simp [ladderLabel]
      have key : ∀ k : Fin 8, k = 1 ∨ k = 3 ∨ k = 6 →
          3 ≤ (nodePoints (ladderSource k)).1 ∧ 3 ≤ (nodePoints (ladderTarget k)).1 := by decide
      have hz3 : (3 : ℝ) ≤ z.1 := by
        refine (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear 3).segment_subset ?_ ?_ hz.2
        all_goals
          show (3 : ℝ) ≤ (E'.node c _).1
          rw [hn]
          show (3 : ℝ) ≤ ((nodePoints _).1 : ℝ)
        · exact_mod_cast (key k hk).1
        · exact_mod_cast (key k hk).2
      have hz1' : z.1 ≤ (1 : ℝ) := hz1
      exact hz3.not_gt (hz1'.trans_lt (by norm_num))
    · have hdm : (d : ℕ) < m := by
        have := d.2
        have := numCrossings_succ hs'
        have : (d : ℕ) ≠ m := fun q => hd (Fin.ext q)
        omega
      exact Set.eq_empty_iff_forall_notMem.1 (hA.2.2.2.2.2.2.1.2.2.1 d hdm) z
        ⟨(convex_convexHull ℝ _).segment_subset (E'.node_mem_hull d _) (E'.node_mem_hull d _)
          hz.2, hzi⟩

end Loop

/-- The step of the standard strand and curl. -/
theorem isPolygonStep_standard (pos : Bool) :
    IsPolygonStep (strand.resolution 0) ((curl pos).resolution 0) 1 corners centre := by
  obtain ⟨S, -⟩ := exists_curlStraightening (agreeOutside pos) (sameInside_refl strand disc 0)
    (sameInside_refl (curl pos) disc 0)
  exact isPolygonStep_loop (agreeOutside pos) _ S (agrees_zero pos S)

variable {N : ℕ}

/-- The piece of putting the loop in, with a coefficient and dots. -/
noncomputable def cupTerm (pos : Bool) (a : SymPoly N ℤ) (i j : ℕ) : LocalTerm N :=
  (a, localPieces disc (FoamBetween.polygonStep (isPolygonStep_standard pos) 1),
    curlDots i j (3 / 4))

/-- The piece of taking it out. -/
noncomputable def capTerm (pos : Bool) (a : SymPoly N ℤ) (i j : ℕ) : LocalTerm N :=
  (a, localPieces disc (FoamBetween.polygonStep (isPolygonStep_standard pos).symm 1),
    curlDots i j (1 / 4))

/-- Dots of a piece of the loop are interior. -/
theorem curlDots_mem {i j : ℕ} {z : ℝ} {d : ((ℝ × ℝ) × ℝ) × ℕ} (hd : d ∈ curlDots i j z) :
    d.1.1 ∈ interior disc := by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hd
  induction k using Fin.addCases with
  | left a => simpa using centre_mem
  | right a => simpa using strandDot_mem

/-- A foam shaped like a piece of the loop and with its dots is that piece inside and walls
outside. -/
theorem isRealizedBy_of_shape {Γ Γ' Δ Δ' : PlaneWeb} {P : Fin 5 → ℝ × ℝ}
    (hP : ∀ j, P j ∈ disc) {T : LocalTerm N} {W₀ : FoamBetween Δ Δ'} {W : FoamBetween Γ Γ'}
    (hW₀ : IsPolygonShaped W₀ P centre 1) (hW : IsPolygonShaped W P centre 1)
    (hpieces : T.pieces = localPieces disc W₀) {i j : ℕ} {z : ℝ}
    (hdots : T.dots = curlDots i j z) (hd : HasDots W (curlDots i j z))
    (hΓ : IsClearOutside disc Γ) (hΓ' : IsClearOutside disc Γ') (hΔ : IsClearOutside disc Δ)
    (hΔ' : IsClearOutside disc Δ') (hbot : innerSegments disc Δ = innerSegments disc Γ)
    (htop : innerSegments disc Δ' = innerSegments disc Γ')
    (hsame : outerSegments disc Γ = outerSegments disc Γ') : T.IsRealizedBy disc W := by
  have hU : Convex ℝ disc := (strictConvex_roundDisc _ _).convex
  have hwall := hW.isWallsOutside hU hP (interior_subset centre_mem) hΓ hΓ' hsame
  refine ⟨hpieces.trans (hW₀.localPieces_congr hW hU hΔ hΔ' hΓ hΓ' hbot htop),
    fun t ht => (hwall.subset_walls t ht).trans (Set.prod_mono ?_ subset_rfl), hwall.walls_subset,
    fun d hd' => curlDots_mem (hdots ▸ hd'), hdots ▸ hd⟩
  refine Set.sdiff_subset_sdiff_left (Set.iUnion₂_subset ?_)
  rintro _ ⟨e, -, rfl⟩
  exact fun x hx => Set.mem_iUnion.2 ⟨e, hx⟩

section Foams

variable {E E' : DrawnDiagram} {m : ℕ} {pos : Bool} (hA : AgreeOutside E E' disc m)
  (hs : SameInside strand E disc 0 m) (hs' : SameInside (curl pos) E' disc 0 m)
  (S : CurlStraightening E E' (crossingIndex hs') true)
  (hS : ∀ d : Fin E.numCrossings, ((S.crossing d).1 : ℕ) = d) {r : E.State} {R : E'.State}
  (h : S.Agrees r R 0) (hc : E'.arcEnd (crossingIndex hs', !true) = (crossingIndex hs', true))
include hA hs hS h

/-- What the two resolutions share with those of the standard diagrams, and with each other. -/
theorem resolutions_in_disc :
    IsClearOutside disc (E.resolution r) ∧ IsClearOutside disc (E'.resolution R) ∧
      IsClearOutside disc (strand.resolution 0) ∧ IsClearOutside disc ((curl pos).resolution 0) ∧
      innerSegments disc (strand.resolution 0) = innerSegments disc (E.resolution r) ∧
      innerSegments disc ((curl pos).resolution 0) = innerSegments disc (E'.resolution R) ∧
      outerSegments disc (E.resolution r) = outerSegments disc (E'.resolution R) := by
  have hU := (strictConvex_roundDisc (4 / 3, 2) (10 / 3))
  have hint : (interior disc).Nonempty := ⟨_, centre_mem⟩
  have clear : ∀ {D : DrawnDiagram} {n : ℕ}, FitsDisc D disc n → ∀ q : D.State,
      IsClearOutside disc (D.resolution q) := fun hD q =>
    isClearOutside_resolution hU.convex hint hD (hasClearSegments_of_strictConvex hU hD) q
  obtain ⟨-, -, -, hE, hE', hf, hf', -, -⟩ := id hA
  have hm := numCrossings_eq hs
  have hm' := numCrossings_succ hs'
  refine ⟨clear hf r, clear hf' R, clear fitsDisc_strand 0, clear (fitsDisc_curl pos) 0,
    innerSegments_resolution_congr hU.convex hint (fun _ => rfl) hE hs fitsDisc_strand hf 0 r
      fun i => ?_,
    innerSegments_resolution_congr hU.convex hint (fun _ => rfl) hE' hs' (fitsDisc_curl pos) hf' 0
      R fun i => ?_,
    outerSegments_resolution_congr hA r R fun d d' hdd hd => ?_⟩
  · rw [innerState, innerState, dif_neg (show ¬0 + i < 0 by omega), dif_neg (by omega)]
  · rw [innerState, innerState]
    by_cases hi : i = 0
    · subst hi
      rw [dif_pos (show 0 + 0 < 1 by omega), dif_pos (by omega)]
      exact h.2.symm
    · rw [dif_neg (show ¬0 + i < 1 by omega), dif_neg (by omega)]
  · have := h.1 d
    rw [show (S.crossing d).1 = d' from Fin.ext ((hS d).trans hdd)] at this
    exact this.symm

include hc

open Classical in
/-- **The foams that put the loop in**, with their matrices. -/
theorem exists_cupFoam (i j : ℕ) :
    ∃ W : FoamBetween (E.resolution r) (E'.resolution R),
      (∀ a : SymPoly N ℤ, (cupTerm pos a i j).IsRealizedBy disc W) ∧
      HasColourBlock (StateSpace.foamMap N ℤ W) (Matrix.of fun g z =>
        algebraMap (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ) ((∑ a ∈ E'.pieceColour R z.1 (.inr (crossingIndex hs', 1)), X a) ^ j) *
          colourBlock (SlabFoam.colourMatrix N
            ((S.isCycleStep_loop hA.2.2.2.2.1 h hc true).slab (dotPower i))) g z) := by
  by_contra hG
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ := resolutions_in_disc hA hs hs' S hS h
  obtain ⟨hn, -⟩ := exists_crossing hs'
  obtain ⟨e, he⟩ := exists_corners hA hs'
  have hp := isPolygonStep_loop hA hs' S h
  obtain ⟨f, hf⟩ := E'.exists_pieceAt (r := R) (x := .inr (crossingIndex hs', 1)) (by
    rw [pieceThickness_ladder (fun e => hA.2.2.2.2.1 e), h.2]; decide)
  have hmid : (1 / 2 : ℝ) • ((E'.resolution R).tail f + (E'.resolution R).head f) = strandDot := by
    show (1 / 2 : ℝ) • (E'.pieceTail (E'.pieceAt R f) + E'.pieceHead (E'.pieceAt R f)) = _
    rw [hf]
    simp [DrawnDiagram.pieceTail, DrawnDiagram.pieceHead, hn, nodePoints, ladderSource,
      ladderTarget, intPoint, strandDot]
    norm_num
  obtain ⟨W, hshape, hdots, hM⟩ := exists_dotted_polygonStep hp (E.isDualWeb_resolution N r)
    (E'.isDualWeb_resolution N R) i j (3 / 4) _ (hmid ▸ upper_dot hp (dotPower i) f)
    (fun _ γ' => γ' f) (fun c => hp.topPigments_polygonStep (dotPower i) c f)
  refine hG ⟨W, fun a => isRealizedBy_of_shape
    (fun k => interior_subset (hull_corners_subset (subset_convexHull ℝ _ ⟨k, rfl⟩)).1)
    (isPolygonShaped_polygonStep _ 1) hshape rfl rfl hdots q₁ q₂ q₃ q₄ q₅ q₆ q₇, ?_⟩
  rw [← SlabFoam.map_toSlab (E.isDualWeb_resolution N r) (E'.isDualWeb_resolution N R)]
  convert SlabFoam.hasColourBlock_map W.toSlab (E.isDualWeb_resolution N r)
    (E'.isDualWeb_resolution N R) using 1
  ext g z
  refine Eq.trans ?_ (hM g.1 z.1).symm
  rw [(colourMatrix_polygonStep_cast e he hp (S.isCycleStep_loop hA.2.2.2.2.1 h hc true)
    (S.hasExits_loop hA.2.2.2.2.1 h hc true) (dotPower i)).1]
  simp only [Matrix.of_apply, colourBlock, Matrix.submatrix_apply]
  congr 4
  rw [← hf]
  exact E'.pieceColour_pieceAt _ f

open Classical in
/-- **The foams that take the loop out**, with their matrices. -/
theorem exists_capFoam (i j : ℕ) :
    ∃ W : FoamBetween (E'.resolution R) (E.resolution r),
      (∀ a : SymPoly N ℤ, (capTerm pos a i j).IsRealizedBy disc W) ∧
      HasColourBlock (StateSpace.foamMap N ℤ W) (Matrix.of fun z g =>
        algebraMap (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ) ((∑ a ∈ E'.pieceColour R z.1 (.inr (crossingIndex hs', 1)), X a) ^ j) *
          colourBlock (SlabFoam.colourMatrix N
            ((S.isCycleStep_loop hA.2.2.2.2.1 h hc true).symm.slab (dotPower i))) z g) := by
  by_contra hG
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ := resolutions_in_disc hA hs hs' S hS h
  obtain ⟨hn, -⟩ := exists_crossing hs'
  obtain ⟨e, he⟩ := exists_corners hA hs'
  have hp := isPolygonStep_loop hA hs' S h
  obtain ⟨f, hf⟩ := E'.exists_pieceAt (r := R) (x := .inr (crossingIndex hs', 1)) (by
    rw [pieceThickness_ladder (fun e => hA.2.2.2.2.1 e), h.2]; decide)
  have hmid : (1 / 2 : ℝ) • ((E'.resolution R).tail f + (E'.resolution R).head f) = strandDot := by
    show (1 / 2 : ℝ) • (E'.pieceTail (E'.pieceAt R f) + E'.pieceHead (E'.pieceAt R f)) = _
    rw [hf]
    simp [DrawnDiagram.pieceTail, DrawnDiagram.pieceHead, hn, nodePoints, ladderSource,
      ladderTarget, intPoint, strandDot]
    norm_num
  obtain ⟨W, hshape, hdots, hM⟩ := exists_dotted_polygonStep hp.symm
    (E'.isDualWeb_resolution N R) (E.isDualWeb_resolution N r) i j (1 / 4) _
    (hmid ▸ lower_dot hp.symm (dotPower i) f)
    (fun γ' _ => γ' f) (fun c => hp.symm.bottomPigments_polygonStep (dotPower i) c f)
  refine hG ⟨W, fun a => isRealizedBy_of_shape
    (fun k => interior_subset (hull_corners_subset (subset_convexHull ℝ _ ⟨_, rfl⟩)).1)
    (isPolygonShaped_polygonStep _ 1) hshape rfl rfl hdots q₂ q₁ q₄ q₃ q₆ q₅ q₇.symm, ?_⟩
  rw [← SlabFoam.map_toSlab (E'.isDualWeb_resolution N R) (E.isDualWeb_resolution N r)]
  convert SlabFoam.hasColourBlock_map W.toSlab (E'.isDualWeb_resolution N R)
    (E.isDualWeb_resolution N r) using 1
  ext z g
  refine Eq.trans ?_ (hM z.1 g.1).symm
  rw [(colourMatrix_polygonStep_cast e he hp (S.isCycleStep_loop hA.2.2.2.2.1 h hc true)
    (S.hasExits_loop hA.2.2.2.2.1 h hc true) (dotPower i)).2]
  simp only [Matrix.of_apply, colourBlock, Matrix.submatrix_apply]
  congr 4
  rw [← hf]
  exact E'.pieceColour_pieceAt _ f

end Foams

end StandardCurl

end FoamCat
