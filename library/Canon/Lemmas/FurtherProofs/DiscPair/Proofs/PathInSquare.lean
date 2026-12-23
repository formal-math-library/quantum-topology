/-
A path off the diagram of the knot of Hayden and Sundberg that joins two strands of a band.
-/
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.SquareFace
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.Raw.Drawing.Component
import Canon.Lemmas.Diagram.Raw.Drawing.FaceRegion
import Canon.Lemmas.Diagram.Raw.Drawing.FreeSides
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Paths between the strands of a band

Let a frame of the knot `J` show the face of the two bands as a square.  A path that joins the two
strands of a band and does not meet the diagram in between runs in this square: the winding numbers
of the flows on the code are constant along the path and inside the square, and at the two strands
they are those of a face.  The diagram has only one face next to both strands.

## Main results

* `FurtherProofs.DiscPair.exists_rightWinding_of_mem_closure`: the winding numbers of a connected
  set that comes close to an arc.
* `FurtherProofs.DiscPair.mem_openSquare_of_path`: the path lies in the square.
-/

noncomputable section

open Set Filter ComplexCurve Diagram Diagram.RawPD Diagram.RawPD.ComplexDrawing
open Knot Knot.HaydenSundberg
open scoped Topology

namespace FurtherProofs.DiscPair

section Drawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k} {ι : Type*}
  {π : P.Crossing → ι}

/-- Some direction points to the right of the arc of a dart. -/
theorem exists_cross_neg (A : P.ComplexDrawing o k) (d : P.Dart) (θ : ℝ) :
    ∃ w : ℂ, cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0 := by
  have hsgn : (o.sgn d : ℂ) ≠ 0 := by
    rcases o.sgn_eq_or d with h | h <;> simp [h]
  have hv := Complex.normSq_pos.2 (mul_ne_zero hsgn (A.velocity_ne_zero (A.comp d)
    (A.par d + o.sgn d * θ)))
  refine ⟨_ * -Complex.I, (cross_mul_self_left _ _).trans_lt ?_⟩
  simpa using hv

/-- The winding numbers of the component on the right of a dart. -/
theorem pieceWinding_eq_of_isRightOf {q : ℂ} {d : P.Dart}
    (hq : A.IsRightOf (connectedComponentIn A.supportᶜ q) d) {x : ℂ}
    (hx : x ∈ connectedComponentIn A.supportᶜ q) :
    A.pieceWinding π (π d.1) x = A.rightWinding π d := by
  funext z
  have hθ : A.len d / 2 ∈ Ioo 0 (A.len d) := ⟨half_pos (A.len_pos d), half_lt_self (A.len_pos d)⟩
  obtain ⟨w, hw⟩ := exists_cross_neg A d (A.len d / 2)
  obtain ⟨ε, h1, h2⟩ :=
    ((hq _ hθ w hw).and (eventually_pieceWinding_eq_rightWinding (π := π) hθ hw z)).exists
  rw [← h2]
  refine congrFun (pieceWinding_eq_of_isPreconnected _ _ isPreconnected_connectedComponentIn
    (disjoint_left.2 fun y hy hy' => ?_) x hx _ h1) z
  obtain ⟨e, -, t, -, rfl⟩ := mem_iUnion₂.1 hy'
  exact connectedComponentIn_subset _ _ hy (A.curve_mem_support _ _)

/-- A connected set off the curves that comes close to an inner point of an arc has the winding
numbers of one of the two sides of the arc. -/
theorem exists_rightWinding_of_mem_closure (hπ : P.IsPieceMap π) {d : P.Dart} {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (A.len d)) {S : Set ℂ} (hS : IsPreconnected S) (hsub : S ⊆ A.supportᶜ)
    (hcl : A.curve (A.comp d) (A.par d + o.sgn d * θ) ∈ closure S) :
    ∃ e, (e = d ∨ e = P.edge d) ∧ ∀ x ∈ S, A.pieceWinding π (π d.1) x = A.rightWinding π e := by
  obtain ⟨q, hq⟩ := A.exists_isRightOf d
  obtain ⟨q', hq'⟩ := A.exists_isRightOf (P.edge d)
  have hθ' : A.len d - θ ∈ Ioo 0 (A.len (P.edge d)) := by
    rw [A.len_edge]
    exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hsame := A.sameParam_arc d θ
  obtain ⟨w, hw⟩ := exists_cross_neg A d θ
  have h2 := hq' _ hθ' (-w) (by
    rw [← A.velocity_eq_of_sameParam hsame, o.sgn_edge, Complex.ofReal_neg, neg_mul,
      cross_neg_left, cross_neg_right, neg_neg]
    exact hw)
  rw [← A.curve_eq_of_sameParam hsame] at h2
  have hcomp : ∀ q, ∀ T : Set ℂ, IsPreconnected T → T ⊆ A.supportᶜ → ∀ x ∈ T, ∀ y ∈ T,
      x ∈ connectedComponentIn A.supportᶜ q → y ∈ connectedComponentIn A.supportᶜ q :=
    fun q T hT hTs x hx y hy hxq => A.subset_component_of_mem hT hTs hx hxq hy
  have hev := eventually_mem_or_mem (A.isSimple_arc d hθ) (fun h0 => by
    rw [cross_real_mul_left, h0, mul_zero] at hw
    exact lt_irrefl _ hw) (hcomp q) (hcomp q') (hq θ hθ w hw) h2
  obtain ⟨x, hx, hxS⟩ := mem_closure_iff_nhds.1 hcl _ hev
  rcases hx (hsub hxS) with h | h
  · exact ⟨d, .inl rfl, fun y hy =>
      pieceWinding_eq_of_isRightOf hq (hcomp q S hS hsub x hxS y hy h)⟩
  · refine ⟨P.edge d, .inr rfl, fun y hy => ?_⟩
    rw [← hπ.edge d]
    exact pieceWinding_eq_of_isRightOf hq' (hcomp q' S hS hsub x hxS y hy h)

end Drawing

section Strand

variable {X : Σ P : PD, P.Orientation} {F : Frame X} {A : X.1.toRaw.ComplexDrawing X.2.toRaw F.n}

/-- The points of a strand of a frame lie on the arc of the drawing, and those that are no
crossings lie inside it. -/
theorem exists_arc_of_mem_strand (hA : ∀ i t, A.curve i t = planeToComplex (F.diagram i t))
    (hcomp : A.comp = F.comp) (hpar : A.par = F.par) {d : X.1.Dart} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ F.strand d) : ∃ θ ∈ Icc 0 (A.len d),
      planeToComplex x = A.curve (A.comp d) (A.par d + X.2.toRaw.sgn d * θ) ∧
        (x ∉ F.diagram.crossings → θ ∈ Ioo 0 (A.len d)) := by
  obtain ⟨θ, hθ, rfl, hoff⟩ := hx
  have hpoint : ∀ e : X.1.Dart, ∀ y, planeToComplex y = A.point e → y ∈ F.diagram.crossings := by
    intro e y hy
    have h1 : A.point e = planeToComplex (F.diagram (F.comp e) (F.par e)) := by
      rw [← hcomp, ← hpar, ← hA]
      rfl
    rw [planeToComplex_injective (hy.trans h1)]
    exact F.isMarking.toRaw.mem_crossings e
  have hs : ∀ θ : ℝ, planeToComplex
      (F.diagram (F.comp d) (F.par d + if X.2.out d = true then θ else -θ)) =
        A.curve (A.comp d) (A.par d + X.2.toRaw.sgn d * θ) := by
    intro θ
    rw [hA, hcomp, hpar]
    congr 3
    show _ = (if X.2.out d = true then (1 : ℝ) else -1) * θ
    split_ifs <;> ring
  have hend : planeToComplex
      (F.diagram (F.comp d) (F.par d + if X.2.out d = true then A.len d else -A.len d)) =
        A.point (X.1.toRaw.edge d) := by
    rw [hs, A.curve_eq_of_sameParam (A.sameParam_arc d (A.len d)), sub_self, mul_zero, add_zero]
    rfl
  have hle : θ ≤ A.len d := by
    by_contra hlt
    exact hoff (A.len d) ⟨A.len_pos d, not_le.1 hlt⟩ (hpoint _ _ hend)
  refine ⟨θ, ⟨hθ, hle⟩, hs θ, fun hc => ⟨hθ.lt_of_ne fun h0 => hc ?_, hle.lt_of_ne fun h0 => hc ?_⟩⟩
  · subst h0
    refine hpoint d _ ((hs 0).trans ?_)
    rw [mul_zero, add_zero]
    rfl
  · subst h0
    exact hpoint _ _ hend

end Strand

section Code

/-- A number for each face of the diagram of `J` next to a strand that the first dart of a band
names. -/
def faceMark (d : Fin 17 × ZMod 4) : ℕ :=
  if d ∈ [(7, 1), (3, 2), (15, 1), (11, 2)] then 1
  else if d ∈ [(2, 0), (16, 3), (3, 1), (7, 2)] then 2
  else if d ∈ [(3, 3), (16, 1), (12, 2), (15, 0)] then 3 else 0

/-- The number does not change on the way around a face. -/
theorem faceMark_next : ∀ d : Fin 17 × ZMod 4,
    faceMark ((knotArcs d.1 d.2).1, (knotArcs d.1 d.2).2 + 1) = faceMark d := by
  decide +kernel

/-- Darts with the same face on their right have the same number. -/
theorem faceMark_eq_of_sameCycle {d d' : knotCode.1.toRaw.Dart}
    (h : (knotCode.1.toRaw.rotPerm * knotCode.1.toRaw.edgePerm).SameCycle d d') :
    faceMark d = faceMark d' := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (faceMark_next _).symm

/-- Only one face lies along both strands that a band joins. -/
theorem eq_of_faceMark_eq : ∀ i : Fin 2, ∀ a ∈ [bandDarts i 0, bandDarts i 1],
    ∀ b ∈ [bandDarts i 2, bandDarts i 3], ∀ a' ∈ [bandDarts i 0, bandDarts i 1],
    ∀ b' ∈ [bandDarts i 2, bandDarts i 3],
      faceMark a = faceMark b → faceMark a' = faceMark b' → a = a' := by
  decide +kernel

/-- The strands that a band joins run between its darts. -/
theorem knotArcs_bandDarts : ∀ i : Fin 2,
    knotArcs (bandDarts i 0).1 (bandDarts i 0).2 = bandDarts i 1 ∧
      knotArcs (bandDarts i 2).1 (bandDarts i 2).2 = bandDarts i 3 := by
  decide +kernel

/-- The diagram of `J` is in one piece. -/
theorem isPieceMap_knotCode : knotCode.1.toRaw.IsPieceMap fun _ => () := by
  have hsymm : Std.Symm fun a b : knotCode.1.toRaw.Crossing =>
      ∃ i : ZMod 4, (knotCode.1.toRaw.edge (a, i)).1 = b := by
    refine ⟨fun a _ ⟨i, hi⟩ => ?_⟩
    subst hi
    exact ⟨(knotCode.1.toRaw.edge (a, i)).2,
      congrArg Prod.fst (knotCode.1.toRaw.edge_edge (a, i))⟩
  have hnext : ∀ c : Fin 17, ∃ n : Fin 34, ((fun d : Fin 17 × ZMod 4 =>
      ((knotArcs d.1 d.2).1, (knotArcs d.1 d.2).2 + 2))^[n] (0, 0)).1 = c := by
    decide +kernel
  have h0 : ∀ c, Relation.ReflTransGen (fun a b : knotCode.1.toRaw.Crossing =>
      ∃ i : ZMod 4, (knotCode.1.toRaw.edge (a, i)).1 = b) (0 : Fin 17) c := by
    intro c
    obtain ⟨n, rfl⟩ := hnext c
    generalize (n : ℕ) = n
    induction n with
    | zero => exact .refl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.tail ⟨_, rfl⟩
  exact ⟨fun _ => rfl, fun c c' _ =>
    (Relation.ReflTransGen.stdSymm.symm _ _ (h0 c)).trans (h0 c')⟩

end Code

/-- **What joins two opposite sides off the diagram lies in the square.** -/
theorem mem_openSquare_of_path {F : Frame knotCode} (hF : HasSquareFace F) (i : Fin 2)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContinuousOn c (Icc (-1) 1))
    (h0 : c (-1) ∈ F.strand (bandDarts i 0) \ F.diagram.crossings)
    (h1 : c 1 ∈ F.strand (bandDarts i 2) \ F.diagram.crossings)
    (hoff : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ j s, F.diagram j s ≠ c t) :
    ∀ t ∈ Ioo (-1 : ℝ) 1, c t ∈ openSquare := by
  obtain ⟨A, hA, -, hcomp, hpar⟩ := F.isMarking.toRaw.exists_complexDrawing
  have hπ := isPieceMap_knotCode
  set π : knotCode.1.toRaw.Crossing → Unit := fun _ => ()
  -- the square in the complex plane
  set U : Set ℂ := Ioo 12 24 ×ℂ Ioo 16 28 with hUdef
  have hmemU : ∀ x, planeToComplex x ∈ U ↔ x ∈ openSquare := fun x => by
    rw [hUdef, Complex.mem_reProdIm, planeToComplex_re, planeToComplex_im]
    rfl
  have hclU : ∀ x : EuclideanSpace ℝ (Fin 2), x 0 ∈ Icc (12 : ℝ) 24 → x 1 ∈ Icc (16 : ℝ) 28 →
      planeToComplex x ∈ closure U := fun x hx hx' => by
    rw [hUdef, Complex.closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num),
      Complex.mem_reProdIm, planeToComplex_re, planeToComplex_im]
    exact ⟨hx, hx'⟩
  have hUpre : IsPreconnected U := by
    rw [hUdef]
    exact (((convex_Ioo 12 24).linear_preimage Complex.reLm).inter
      ((convex_Ioo 16 28).linear_preimage Complex.imLm)).isPreconnected
  have hUsub : U ⊆ A.supportᶜ := by
    rintro q hq ⟨j, t, rfl⟩
    rw [hA] at hq
    exact hF.notMem j t ((hmemU _).1 hq)
  have hstrand : ∀ d x, x ∈ F.strand d → planeToComplex x ∈ A.pieceSet π () := by
    intro d x hx
    obtain ⟨θ, hθ, he, -⟩ := exists_arc_of_mem_strand hA hcomp hpar hx
    rw [he]
    exact curve_mem_pieceSet hπ d hθ
  -- a connected set off the diagram that comes close to both ends of the path
  have key : ∀ S : Set ℂ, IsPreconnected S → S ⊆ A.supportᶜ → planeToComplex (c (-1)) ∈ closure S →
      planeToComplex (c 1) ∈ closure S → ∃ a ∈ [bandDarts i 0, bandDarts i 1],
        ∃ b ∈ [bandDarts i 2, bandDarts i 3], faceMark a = faceMark b ∧
          ∀ x ∈ S, A.pieceWinding π () x = A.rightWinding π a := by
    intro S hS hsub h0' h1'
    obtain ⟨θ, -, e, hθ⟩ := exists_arc_of_mem_strand hA hcomp hpar h0.1
    obtain ⟨θ', -, e', hθ'⟩ := exists_arc_of_mem_strand hA hcomp hpar h1.1
    rw [e] at h0'
    rw [e'] at h1'
    obtain ⟨a, ha, hwa⟩ := exists_rightWinding_of_mem_closure hπ (hθ h0.2) hS hsub h0'
    obtain ⟨b, hb, hwb⟩ := exists_rightWinding_of_mem_closure hπ (hθ' h1.2) hS hsub h1'
    obtain ⟨x, hx⟩ := closure_nonempty_iff.1 ⟨_, h0'⟩
    refine ⟨a, ?_, b, ?_, faceMark_eq_of_sameCycle (sameCycle_of_rightWinding_eq hπ rfl
      ((hwa x hx).symm.trans (hwb x hx))), hwa⟩
    · rcases ha with rfl | rfl
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_singleton.2
        (knotArcs_bandDarts i).1)]
    · rcases hb with rfl | rfl
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_singleton.2
        (knotArcs_bandDarts i).2)]
  -- the path and the square are two such sets
  set S : Set ℂ := (fun t => planeToComplex (c t)) '' Ioo (-1) 1
  have hcont : ContinuousOn (fun t => planeToComplex (c t)) (closure (Ioo (-1 : ℝ) 1)) := by
    rw [closure_Ioo (by norm_num)]
    exact planeToComplex.continuous.comp_continuousOn hc
  have hclS : ∀ t ∈ Icc (-1 : ℝ) 1, planeToComplex (c t) ∈ closure S := fun t ht =>
    hcont.image_closure ⟨t, by rwa [closure_Ioo (by norm_num)], rfl⟩
  have hSsub : S ⊆ A.supportᶜ := by
    rintro _ ⟨t, ht, rfl⟩ ⟨j, s, hjs⟩
    rw [hA] at hjs
    exact hoff t ht j s (planeToComplex_injective hjs)
  obtain ⟨a, ha, b, hb, hab, hS⟩ := key S
    (isPreconnected_Ioo.image _ (hcont.mono subset_closure)) hSsub
    (hclS _ ⟨le_rfl, by norm_num⟩) (hclS _ ⟨by norm_num, le_rfl⟩)
  have hends : ∀ i, (∀ x ∈ F.strand (bandDarts i 0), planeToComplex x ∈ closure U) ∧
      ∀ x ∈ F.strand (bandDarts i 2), planeToComplex x ∈ closure U := by
    rw [Fin.forall_fin_two, hF.right, hF.left, hF.bottom, hF.top]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rintro x ⟨hx, hx'⟩
    exacts [hclU x (by rw [hx]; norm_num) hx', hclU x (by rw [hx]; norm_num) hx',
      hclU x hx' (by rw [hx]; norm_num), hclU x hx' (by rw [hx]; norm_num)]
  obtain ⟨a', ha', b', hb', hab', hU⟩ := key U hUpre hUsub
    ((hends i).1 _ h0.1) ((hends i).2 _ h1.1)
  obtain rfl := eq_of_faceMark_eq i a ha b hb a' ha' b' hb' hab hab'
  -- so the path is in the component of the square
  intro t ht
  have hoffU : ∀ q, q ∉ A.support → q ∉ A.pieceSet π () := by
    intro q hq hq'
    obtain ⟨e, -, t, -, rfl⟩ := mem_iUnion₂.1 hq'
    exact hq (A.curve_mem_support _ _)
  have hcen : (⟨18, 22⟩ : ℂ) ∈ U := by
    rw [hUdef, Complex.mem_reProdIm]
    constructor <;> constructor <;> norm_num
  have hct : planeToComplex (c t) ∈ S := ⟨t, ht, rfl⟩
  have hcon := mem_connectedComponentIn_of_pieceWinding_eq hπ (0 : Fin 17)
    (hoffU _ (hUsub hcen)) (hoffU _ (hSsub hct)) ((hU _ hcen).trans (hS _ hct).symm)
  refine (hmemU _).1 (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
    (isOpen_Ioo.reProdIm isOpen_Ioo) ⟨_, mem_connectedComponentIn (hoffU _ (hUsub hcen)), hcen⟩
    ?_ hcon)
  rintro q ⟨hq, hq'⟩
  have hqp := connectedComponentIn_subset _ _ hq'
  obtain ⟨x, rfl⟩ : ∃ x, planeToComplex x = q :=
    ⟨!₂[q.re, q.im], Complex.ext (planeToComplex_re _) (planeToComplex_im _)⟩
  rw [Complex.closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num),
    Complex.mem_reProdIm, planeToComplex_re, planeToComplex_im] at hq
  obtain ⟨hx, hy⟩ := hq
  have hno : ∀ d, x ∉ F.strand d := fun d hd => hqp (hstrand d x hd)
  refine (hmemU x).2 ⟨⟨hx.1.lt_of_ne fun h => ?_, hx.2.lt_of_ne fun h => ?_⟩,
    hy.1.lt_of_ne fun h => ?_, hy.2.lt_of_ne fun h => ?_⟩
  · exact hno (bandDarts 0 2) (hF.left ▸ ⟨h.symm, hy⟩)
  · exact hno (bandDarts 0 0) (hF.right ▸ ⟨h, hy⟩)
  · exact hno (bandDarts 1 0) (hF.bottom ▸ ⟨h.symm, hx⟩)
  · exact hno (bandDarts 1 2) (hF.top ▸ ⟨h, hx⟩)

end FurtherProofs.DiscPair

end
