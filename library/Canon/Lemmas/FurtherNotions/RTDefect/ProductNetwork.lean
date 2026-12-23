/-
Planar networks of a Frobenius object whose coupons are read as pieces.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponPieces
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Sliced

/-!
# Networks of pieces

A planar network of a symmetric Frobenius object all of whose coupons read, in every row, as paths
of pieces has a word: its value is that of the word, and the colourings of its components are those
of the word.  Products and coproducts are such coupons.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.IsPieceNetwork`: networks of such coupons.

## Main results

* `DefectTQFT.FrobeniusNetwork.IsPieceNetwork.exists_word`: the word of a network without bottom
  points.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A] {X Y : Boundary C}

/-- A planar network of `A` whose coupons read as pieces. -/
structure IsPieceNetwork (D : Diagram X Y) : Prop where
  /-- The network lies in the plane with upright coupons. -/
  isUpright : IsUprightDiagram D
  /-- All ribbons carry `A`. -/
  colour : ∀ r, D.colouring.ribbon r = A
  /-- Ribbons at coupons are directed from bottom base to top base. -/
  dir : ∀ r e c top, (r, e) ∈ D.graph.legs c top → D.graph.dir r = true
  /-- The coupons read as pieces. -/
  coupon : ∀ c, ReadsAsPieces A (D.graph.legs c false).length (D.graph.legs c true).length
    (Arrow.mk (D.colouring.coupon c))

variable {A} [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

open Classical in
/-- A piece with one coupon and no horizontal point reads as a path. -/
theorem IsPieceNetwork.exists_path_of_coupon {D : Diagram X Y}
    (hD : IsPieceNetwork A D) (h1 : D.graph.coupons = 1) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0) :
    ∃ π : Path X.colWord.length Y.colWord.length,
      Reads A (planarValue hθ D hX hY) (π.eval A) ∧
      ∀ h t, π.kernel h t = Nat.card (colourings (planarTrace D)
        (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim (ofCol h) (ofCol t))) := by
  obtain ⟨L⟩ := exists_couponLanes hD.isUpright h1 hmono
  have hlist : ∀ ls : List (Fin D.graph.ribbons),
      ls.map (endOf D) = row A (ls.map fun r => (endOf D r).2) := fun ls => by
    rw [row, List.map_map]
    exact List.map_congr_left fun r _ => Prod.ext (hD.colour r) rfl
  have hrep : ∀ ls : List (Fin D.graph.ribbons), (∀ r ∈ ls, r ∈ L.below ++ L.above) →
      ls.map (endOf D) = row A (List.replicate ls.length true) := fun ls h => by
    rw [hlist]
    exact congrArg (row A) (List.eq_replicate_iff.2 ⟨List.length_map _, fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      rw [L.endOf_leg hD.dir (h r hr)]⟩)
  obtain ⟨g, hg⟩ := L.exists_legHom hD.dir
  have hc := hD.coupon L.coupon
  rw [L.legs_false, L.legs_true, List.length_map, List.length_map] at hc
  obtain ⟨π, hπ, hk⟩ := hc.exists_path_of_eq A (hlist L.lefts)
    (hrep L.below fun r hr => List.mem_append_left _ hr)
    (hrep L.above fun r hr => List.mem_append_right _ hr) (hlist L.rights)
    (L.colWord_face_split hD.isUpright hX hY).1 (L.colWord_face_split hD.isUpright hX hY).2 g hg
  refine ⟨π, ?_, fun h t => ?_⟩
  · rw [L.planarValue_eq hθ hD.isUpright hX hY hmono g hg]
    exact hπ
  · rw [hk, L.card_colourings hD.isUpright hX hY]
    simp only [List.length_map]

variable (hs : TensorCat.IsSymmetricAlgebra A θ ε[A])

include hs in
/-- A piece with one event at most reads as a path with the counts of its trace. -/
theorem IsPieceNetwork.exists_path_of_isSlicedBetween {B B' : Boundary C} {T : Diagram X Y}
    {D : Diagram B B'} {a b : ℝ} (hD : IsPieceNetwork A D) (h : IsPiece T D a b) (hab : a < b)
    (hS : IsSlicedBetween D a b) (hX : X.IsCentred) (hY : Y.IsCentred) :
    ∃ π : Path X.colWord.length Y.colWord.length,
      Reads A (planarValue hθ T hX hY) (π.eval A) ∧
      ∀ h t, π.kernel h t = Nat.card (colourings (planarTrace T)
        (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim (ofCol h) (ofCol t))) := by
  have key : ∀ T' : Diagram X Y, T'.figure = T.figure →
      planarValue hθ T' hX hY = planarValue hθ T hX hY ∧ planarTrace T' = planarTrace T :=
    fun T' e => ⟨by rw [planarValue, planarValue,
      Diagram.presentedVal_eq_of_figure_eq hθ hX hY e], planarTrace_eq_of_figure_eq e⟩
  have hcol : ∀ T' : Diagram X Y, T'.figure = T.figure → ∀ r, T'.colouring.ribbon r = A :=
    fun T' e r => by
      have h' : IsPiece T' D a b := by rw [IsPiece, e]; exact h
      obtain ⟨r', -, -, -, -, e', -⟩ := h'.exists_point r (left_mem_Icc.2 zero_le_one)
      rw [e', hD.colour]
  have hplane : ∀ T' : Diagram X Y, IsPiece T' D a b → T'.InCentrePlane :=
    fun _ h' => h'.inCentrePlane hD.isUpright.inPlane
  rcases hS with ⟨hc, hone⟩ | ⟨hmono, c, hin, honly⟩
  · obtain ⟨T', e, hdir, hu, h0, hturn⟩ :=
      h.exists_turn_upright hplane hD.isUpright.annular hab hc hone
    obtain ⟨e₁, e₂⟩ := key T' e
    rw [← e₁, ← e₂]
    have : IsEmpty (Fin T'.graph.coupons) := by rw [h0]; exact Fin.isEmpty
    exact exists_path_of_turn A hθ hs ⟨hu.annular, hcol T' e, fun r _ _ _ _ => hdir r, hu.inPlane,
      fun c => isEmptyElim c, fun c => isEmptyElim c⟩ h0 hX hY hturn
  · obtain ⟨T', e, hdir, hu, h1, hmono', hc'⟩ := h.exists_coupon_upright hplane hab hmono hin honly
      (fun r e top hm => ⟨hD.isUpright.ends r e c top hm, hD.dir r e c top hm⟩)
      (hD.isUpright.upright c) (hD.isUpright.legs_ne c)
    obtain ⟨e₁, e₂⟩ := key T' e
    rw [← e₁, ← e₂]
    refine IsPieceNetwork.exists_path_of_coupon hθ ⟨hu, hcol T' e, fun r _ _ _ _ => hdir r,
      fun c' => ?_⟩ h1 hX hY hmono'
    obtain ⟨harr, -, hl⟩ := hc' c'
    rw [harr, (hl false).length_eq, (hl true).length_eq]
    exact hD.coupon c

include hs in
/-- **A network without bottom points reads as a word with the counts of its trace.** -/
theorem IsPieceNetwork.exists_word {D : Diagram X Y} (hD : IsPieceNetwork A D) (hX : X.IsCentred)
    (hY : Y.IsCentred) (hX0 : X.colWord.length = 0) :
    ∃ w : Word Y.colWord.length, Reads (p := 0) A (planarValue hθ D hX hY) (w.eval A) ∧
      ∀ t, w.count t =
        Nat.card (colourings (planarTrace D) (edgePoints Y true) (ofCol t)) := by
  have : IsEmpty (Fin X.colWord.length) := by rw [hX0]; exact Fin.isEmpty
  obtain ⟨P, E, hE, n, z, hu, hfr, -, -, -, -, hval, hcount, hz, h0, h1, hcut, hS⟩ :=
    exists_sliced_upright hθ hD.isUpright hX hY
  have hD' : IsPieceNetwork A (E.ofShape _ hE) := ⟨hu, hD.colour, hD.dir, hD.coupon⟩
  obtain ⟨w, hw, hc⟩ := exists_word_of_pieces A hθ hu.inPlane hfr hX hY hX0 z hz h0 h1 hcut
    fun i _ _ _ hV hW hT =>
      hD'.exists_path_of_isSlicedBetween hθ hs hT (hz Fin.castSucc_lt_succ) (hS i) hV hW
  refine ⟨w, by simpa only [planarValue, hval] using hw, fun t => (hc t).trans ?_⟩
  have e := hcount (Sum.elim (fun i => isEmptyElim i) (ofCol t))
  rwa [colourings_sumElim_of_isEmpty, colourings_sumElim_of_isEmpty] at e

end DefectTQFT.FrobeniusNetwork
