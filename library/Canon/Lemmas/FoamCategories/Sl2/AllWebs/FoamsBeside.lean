/-
Foams beside further webs are whiskered 2-morphisms of all sl2 webs and foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.AllFoams
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.MovedFoams

/-!
# Foams beside further webs

Two webs `f` and `g` are continued by a web `q` above and a web `p` below. With the identity over
`p` and `q` a foam in space from `f` to `g` is one between the longer webs, at the place where `f`
and `g` are in them. It is the whiskered 2-morphism of `FoamCat.Sl2.AllWebs m False ℤ`.

* `FoamCat.Sl2.AllWebs.belowRows`: the place of a web below further rows.
* `FoamCat.Sl2.AllWebs.exists_isClassOf_whisker`: **foams beside further webs are whiskered
  2-morphisms.**
-/

open CategoryTheory PresentedBicategory GlFoam GlFoam.Brick FloerLinks
open scoped Bicategory

noncomputable section

/-- A piece that is moved there and back. -/
theorem FloerLinks.OrientedAffine.symm_term_term (A : OrientedAffine) {N : ℕ}
    (T : FoamCat.LocalTerm N) : A.symm.term (A.term T) = T := by
  have h : ∀ v, planeMap A.symm.perm (planeMap A.perm v) = v := fun v =>
    Prod.ext (A.map.symm_apply_apply v.1) rfl
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · refine (Set.image_image _ _ _).trans ?_
    simp only [h]
    exact Set.image_id _
  · refine (List.map_map ..).trans ?_
    simp only [Function.comp_def, h]
    exact List.map_id _

namespace FoamCat.Sl2.AllWebs

variable {h h' : Level} {u v p q : List Row} {M k a b : ℕ}

/-- The heights of a web that is continued above and below, with repeated levels in between. -/
theorem height_between (hp : wordAct Row.act p (some h) = some h') (i j : ℤ) :
    height h (padRows 0 a q ++ u ++ padRows a 0 p) (i, ((q.length + a : ℕ) : ℤ) + j) =
      height h' u (i, j) + ((q.drop (((q.length + a : ℕ) : ℤ) + j).toNat).sum i +
        ((p.drop (j.toNat - u.length - a)).sum i - p.sum i)) := by
  have h0 : ∀ n k : ℕ, ((List.replicate n (0 : Row)).drop k).sum = 0 := fun n k => by simp
  simp only [height, padRows, sum_drop_append, h0, List.length_append, List.length_replicate,
    add_zero, zero_add, eq_of_wordAct_eq hp, Finsupp.add_apply, Nat.sub_zero]
  rw [show (((q.length + a : ℕ) : ℤ) + j).toNat - (q.length + a) = j.toNat by omega,
    show (((q.length + a : ℕ) : ℤ) + j).toNat - (q.length + a + u.length) - a =
      j.toNat - u.length - a by omega]
  ring

/-- Where two webs are seen after they are continued above and below, they are seen themselves, in
the webs that are moved back. -/
theorem exists_seenAt_of_between (hp : wordAct Row.act p (some h) = some h')
    (hlen : v.length = u.length) {H H' : ℤ × ℤ →₀ ℤ}
    (hH : SeenAt M (padRows 0 a q ++ u ++ padRows a 0 p).length b (k, 0)
      (height h (padRows 0 a q ++ u ++ padRows a 0 p))
      (height h (padRows 0 a q ++ v ++ padRows a 0 p)) H H') :
    ∃ G G', moveHeight (0, (q.length + a : ℕ)) G = H ∧ moveHeight (0, (q.length + a : ℕ)) G' = H' ∧
      SeenAt M u.length a (k, 0) (height h' u) (height h' v) G G' := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = q.length + a := ⟨_, rfl⟩
  have back : ∀ H, ∃ G, moveHeight (0, (n : ℤ)) G = H := fun H =>
    ⟨moveHeight (-(0, (n : ℤ))) H, by simpa using moveHeight_neg_moveHeight (-(0, (n : ℤ))) H⟩
  have move : ∀ (G : ℤ × ℤ →₀ ℤ) (i j : ℤ), moveHeight (0, (n : ℤ)) G (i, n + j) = G (i, j) :=
    fun G i j => by simpa using moveHeight_add_apply (0, (n : ℤ)) (i, j) G
  have height := fun u i j => height_between (u := u) (a := a) (q := q) hp i j
  simp only [← hn] at height ⊢
  obtain ⟨G, rfl⟩ := back H
  obtain ⟨G', rfl⟩ := back H'
  obtain ⟨h₁, ⟨c, h₂⟩, h₃⟩ := hH
  refine ⟨G, G', rfl, rfl, isBounded_moveHeight.1 h₁, ⟨c, fun i j hi hi' hj hj' => ?_⟩,
    fun ⟨i, j⟩ => ?_⟩
  · have hl : (padRows 0 a q ++ u ++ padRows a 0 p).length = n + u.length + (a + p.length) := by
      simp [padRows, hn, add_assoc]
    have := h₂ i (n + j) hi hi' (by omega) (by rw [hl]; push_cast; omega)
    rw [move, sub_zero, height, List.drop_eq_nil_of_le (by omega),
      show j.toNat - u.length - a = 0 by omega] at this
    simpa using this
  · have := h₃ (i, n + j)
    rw [height, height, hlen, add_sub_add_right_eq_sub, Prod.mk_add_mk, add_left_comm, move,
      move] at this
    exact this

/-- The translation of the plane that moves a web to its place below the rows `q` and `a` repeated
levels. -/
abbrev belowRows (q : List Row) (a : ℕ) : OrientedAffine := brickShift (0, (q.length + a : ℕ))

variable {U : Set (ℝ × ℝ)} {P : LocalTerm 2}

/-- A foam between two webs is one between the webs after they are continued. -/
theorem IsPiece.between (hP : IsPiece M k a U h' u v P)
    (hp : wordAct Row.act p (some h) = some h') (hlen : v.length = u.length) :
    IsPiece M k b ((belowRows q a).map '' U) h (padRows 0 a q ++ u ++ padRows a 0 p)
      (padRows 0 a q ++ v ++ padRows a 0 p) ((belowRows q a).term P) := fun H H' hH => by
  obtain ⟨G, G', rfl, rfl, h⟩ := exists_seenAt_of_between hp hlen hH
  obtain ⟨V, hV⟩ := hP G G' h
  exact ⟨_, (belowRows q a).isRealizedBy_term (isRenaming_moveHeight _ G)
    (isRenaming_moveHeight _ G') hV⟩

/-- The order of two translations does not matter. -/
theorem place_comm (z z' : ℤ × ℤ) (F : FreeAlgebra (SymPoly 2 ℤ) Move) :
    place z (place z' F) = place z' (place z F) := by
  refine DFunLike.congr_fun (?_ : (place z).comp (place z') = (place z').comp (place z)) F
  ext x
  cases x <;> simp [place_ι, Move.add, add_left_comm]

/-- After two webs are continued, a foam between them evaluates like the same elementary foams,
written between the further rows. -/
theorem EvaluatesLike.between {σ : Cell} (hσ : σ ∈ localCells)
    (hP : EvaluatesLike M k a U h' u v σ P) (hp : wordAct Row.act p (some h) = some h')
    (hlen : v.length = u.length) :
    EvaluatesLike M k b ((belowRows q a).map '' U) h (padRows 0 a q ++ u ++ padRows a 0 p)
      (padRows 0 a q ++ v ++ padRows a 0 p) (whisk ℤ (padRows 0 a q) (padRows a 0 p) σ)
        ((belowRows q a).term P) := fun H H' V hH hV => by
  obtain ⟨G, G', rfl, rfl, h⟩ := exists_seenAt_of_between hp hlen hH
  have hW := (belowRows q a).symm.isRealizedBy_term (isRenaming_moveHeight _ G).symm
    (isRenaming_moveHeight _ G').symm hV
  rw [OrientedAffine.symm_term_term, Set.image_image,
    show (fun x => (belowRows q a).symm.map ((belowRows q a).map x)) '' U = U by
      simp [OrientedAffine.symm]] at hW
  rw [mem_localCells.1 hσ, place_comm, show (padRows 0 a q).length = q.length + a by simp [padRows]]
  refine place_mem_frameValues _ le_rfl (zero_add _).le (by positivity) (by
    simp [padRows]
    omega) (hP G G' _ h hW) fun A A' B B' hA hB => ?_
  exact congrArg oppositeValue (IsRenamed.polynomialValue_eq (X := (A.stack _).stack B)
    (X' := (A'.stack V).stack B') (SlabFoam.isRenamed_stack (F := (A.stack _).toSlab)
      (F' := (A'.stack V).toSlab) (G := B.toSlab) (G' := B'.toSlab) (SlabFoam.isRenamed_stack
        (F := A.toSlab) (F' := A'.toSlab) (G := FoamBetween.toSlab _) (G' := V.toSlab) hA
          (isRenamed_mapVertices_symm _)) hB) 2)

variable {m : ℕ} {ℓ ℓ' ℓ₀ : Labels m}

/-- **A foam beside further webs** is the whiskered 2-morphism. The foam `P` from `f` to `g` is
moved to the place of these webs between `q` above and `p` below, and over `p` and `q` there is the
identity. -/
theorem exists_isClassOf_whisker {x y : AllWebs m False ℤ} (hx : x = some ℓ) (hy : y = some ℓ')
    (f g : x ⟶ y) :
    ∃ N : ℕ, ∀ k e : ℕ, N ≤ k → N ≤ e → ∃ M : ℕ, ∀ (s t t' a : ℕ) (U : Set (ℝ × ℝ)),
      M ≤ s → M ≤ t → f.hom.1.length + t = g.hom.1.length + t' →
        IsLadderDisc (k + m + e) (s + f.hom.1.length + t) a U → ∀ P : LocalTerm 2,
          IsPiece (k + m + e) k a U (labelLevel ℓ) (padRows s t f.hom.1) (padRows s t' g.hom.1) P →
            ∀ {w z : AllWebs m False ℤ}, w = some ℓ₀ → ∀ (p : w ⟶ x) (q : y ⟶ z) (b : ℕ),
              IsPiece (k + m + e) k b ((belowRows q.hom.1 a).map '' U) (labelLevel ℓ₀)
                (pad a 0 p ≫ pad s t f ≫ pad 0 a q).hom.1 (pad a 0 p ≫ pad s t' g ≫ pad 0 a q).hom.1
                  ((belowRows q.hom.1 a).term P) ∧
              ∀ η : pad s t f ⟶ pad s t' g, IsClassOf (k + m + e) k a U ℓ P η →
                IsClassOf (k + m + e) k b ((belowRows q.hom.1 a).map '' U) ℓ₀
                  ((belowRows q.hom.1 a).term P) (pad a 0 p ◁ η ▷ pad 0 a q) := by
  obtain ⟨N, hN⟩ := exists_evaluatesLike hx hy f g
  refine ⟨N, fun k e hk he => ?_⟩
  obtain ⟨M, hM⟩ := hN k e hk he
  refine ⟨M, fun s t t' a U hs ht hlen hU P hP w z hw p q b => ?_⟩
  obtain ⟨⟨σ, hσ, hσ', h⟩, -⟩ := hM s t t' a U hs ht hlen hU P hP
  have hsum := sum_eq_sum hx hy (pad s t f) (pad s t' g)
  have hlen' : (padRows s t' g.hom.1).length = (padRows s t f.hom.1).length := by
    simp [padRows, hlen]
  subst hx hy hw
  refine ⟨hP.between p.hom.2 hlen', fun η hη => ?_⟩
  obtain rfl : ⟨Hom₂.mk _ σ hσ⟩ = η := IsClassOf.eq rfl hsum hP ⟨σ, hσ, rfl, h⟩ hη
  refine ⟨_, _, rfl, ?_⟩
  rw [whisk_whisk, List.nil_append]
  exact h.between hσ' p.hom.2 hlen'

end FoamCat.Sl2.AllWebs
