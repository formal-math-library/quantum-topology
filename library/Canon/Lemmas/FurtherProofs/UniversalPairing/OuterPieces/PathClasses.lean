/-
Path classes in a piece of a space, and the loops which they give along arcs.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.PieceArcs
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Exchange

/-!
# Path classes in two pieces

A class of paths in a piece `P` of a space gives a loop, along arcs from a base point to its ends.
If `P` is injective on fundamental groups, the class is determined by the loop.  So a correspondence
of the loops through two pieces of two spaces, in a group that contains both fundamental groups, is
one of the path classes.  It is given for points of a surface `S` in both pieces: by conjugation
with elements that do the same for the loops of `S`.

## Main definitions

* `UniversalPairing.arcLoop`: the loop of a class of paths in a piece.

## Main results

* `UniversalPairing.range_arcLoop`, `UniversalPairing.arcLoop_injective`: these are the loops
  through the piece, each from one class.
* `UniversalPairing.exists_arcEquiv_of_bijOn`: the correspondence of the path classes.
* `UniversalPairing.exists_arcEquiv_of_pieceArcs`: the case of a conjugation.
-/

open CategoryTheory Function Set

noncomputable section

namespace UniversalPairing

section Groupoid

variable {C D D' : Type*} [Groupoid C] [Groupoid D] [Groupoid D'] {F : C ⥤ D} {F' : C ⥤ D'}
  {I : Type*} {o : I → C}

/-- Bijections of the arrows between some objects, one in each component, extend to all objects. -/
theorem exists_arrowEquiv (ho : ∀ s, ∃ i, Nonempty (o i ⟶ s))
    (ψ : ∀ i k, (F.obj (o i) ⟶ F.obj (o k)) ≃ (F'.obj (o i) ⟶ F'.obj (o k)))
    (hψ : ∀ i k l x y, ψ i l (x ≫ y) = ψ i k x ≫ ψ k l y)
    (hψF : ∀ i k σ, ψ i k (F.map σ) = F'.map σ) :
    ∃ φ : ∀ s t, (F.obj s ⟶ F.obj t) ≃ (F'.obj s ⟶ F'.obj t),
      (∀ s t u x y, φ s u (x ≫ y) = φ s t x ≫ φ t u y) ∧
        (∀ s t σ, φ s t (F.map σ) = F'.map σ) ∧ ∀ i k, φ (o i) (o k) = ψ i k := by
  choose k σ using fun s => ho s
  let σ' s := (σ s).some
  let φ (s t : C) : (F.obj s ⟶ F.obj t) ≃ (F'.obj s ⟶ F'.obj t) :=
    { toFun x := inv (F'.map (σ' s)) ≫ ψ _ _ (F.map (σ' s) ≫ x ≫ inv (F.map (σ' t))) ≫
        F'.map (σ' t)
      invFun y := inv (F.map (σ' s)) ≫ (ψ _ _).symm (F'.map (σ' s) ≫ y ≫ inv (F'.map (σ' t))) ≫
        F.map (σ' t)
      left_inv x := by simp
      right_inv y := by simp }
  have hφ s t x : φ s t x = inv (F'.map (σ' s)) ≫ ψ _ _ (F.map (σ' s) ≫ x ≫ inv (F.map (σ' t))) ≫
    F'.map (σ' t) := rfl
  refine ⟨φ, fun s t u x y => ?_, fun s t τ => ?_, fun i l => Equiv.ext fun x => ?_⟩
  · have h : F.map (σ' s) ≫ (x ≫ y) ≫ inv (F.map (σ' u)) =
        (F.map (σ' s) ≫ x ≫ inv (F.map (σ' t))) ≫ F.map (σ' t) ≫ y ≫ inv (F.map (σ' u)) := by simp
    rw [hφ, h, hψ, hφ, hφ]
    simp
  · have h : F.map (σ' s) ≫ F.map τ ≫ inv (F.map (σ' t)) = F.map (σ' s ≫ τ ≫ inv (σ' t)) := by
      simp
    rw [hφ, h, hψF]
    simp
  · rw [hφ, hψ _ i, hψ _ l, hψF, ← F.map_inv, hψF]
    simp

end Groupoid

section Loop

variable {M : Type*} [TopologicalSpace M] {a : M} {P : Set M} {x y z : P}

/-- The class in the space of a class of paths in a piece. -/
def spaceArrow (p : FundamentalGroupoid.mk x ⟶ .mk y) :
    FundamentalGroupoid.mk (inclusionMap P x) ⟶ .mk (inclusionMap P y) :=
  (FundamentalGroupoid.map (inclusionMap P)).map p

/-- Concatenated paths have concatenated classes. -/
theorem spaceArrow_comp (p : FundamentalGroupoid.mk x ⟶ .mk y)
    (r : FundamentalGroupoid.mk y ⟶ .mk z) : spaceArrow (p ≫ r) = spaceArrow p ≫ spaceArrow r :=
  (FundamentalGroupoid.map (inclusionMap P)).map_comp p r

/-- The loop along an arc, a path in a piece, and back along another arc. -/
def arcLoop (g : Path a (inclusionMap P x)) (g' : Path a (inclusionMap P y))
    (p : FundamentalGroupoid.mk x ⟶ .mk y) : FundamentalGroup M a :=
  arrow g ≫ spaceArrow p ≫ inv (arrow g')

variable (g : Path a (inclusionMap P x)) (g' : Path a (inclusionMap P y))
  (g'' : Path a (inclusionMap P z))

/-- The loop of a concatenation is the product, with the first path on the right. -/
theorem arcLoop_comp (p : FundamentalGroupoid.mk x ⟶ .mk y) (r : FundamentalGroupoid.mk y ⟶ .mk z) :
    arcLoop g g'' (p ≫ r) = arcLoop g' g'' r * arcLoop g g' p := by
  change _ = arcLoop g g' p ≫ arcLoop g' g'' r
  simp [arcLoop, spaceArrow_comp]

/-- These are the loops through the piece. -/
theorem range_arcLoop : range (arcLoop g g') = pieceArcs P g g' := by
  ext l
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    refine ⟨γ.map (inclusionMap P).continuous, fun t => (γ t).2, ?_⟩
    simp only [arcLoop, ← Groupoid.inv_eq_inv]
    rfl
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨pathArrow ⟨⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩, Subtype.ext γ.source,
      Subtype.ext γ.target⟩, ?_⟩
    simp only [arcLoop, ← Groupoid.inv_eq_inv]
    rfl

/-- In a piece that is injective on fundamental groups, the loop determines the class. -/
theorem arcLoop_injective (h : Injective (FundamentalGroup.map (inclusionMap P) x)) :
    Injective (arcLoop g g') := fun p r hpr => by
  have h1 : spaceArrow p = spaceArrow r :=
    (cancel_mono (inv (arrow g'))).1 ((cancel_epi (arrow g)).1 hpr)
  have h2 : spaceArrow (p ≫ inv r) = spaceArrow (𝟙 _) := by
    rw [← IsIso.hom_inv_id r, spaceArrow_comp, spaceArrow_comp, h1]
  exact (cancel_mono (inv r)).1 ((h h2).trans (IsIso.hom_inv_id r).symm)

/-- The loops of a surface in the piece. -/
theorem arcLoop_map {S : Type*} [TopologicalSpace S] (σ : C(S, P)) {s : S}
    (g : Path a (inclusionMap P (σ s))) (c : FundamentalGroup S s) :
    arcLoop g g ((FundamentalGroupoid.map σ).map c) =
      peripheral ((inclusionMap P).comp σ) (s := s) g c := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  rw [peripheral_apply]
  change arrow g ≫ _ ≫ inv (arrow g) = _
  rw [← Groupoid.inv_eq_inv]
  rfl

end Loop

/-- If all paths from one point to another are those of a surface, so are the paths back. -/
theorem exists_pathArrow_eq {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {σ : C(S, X)}
    {s t : S} (h : ∀ p : FundamentalGroupoid.mk (σ s) ⟶ .mk (σ t),
      ∃ β : Path s t, pathArrow (β.map σ.continuous) = p)
    (p : FundamentalGroupoid.mk (σ t) ⟶ .mk (σ s)) :
    ∃ β : Path t s, pathArrow (β.map σ.continuous) = p := by
  obtain ⟨β, hβ⟩ := h (Groupoid.inv p)
  exact ⟨β.symm, (congrArg Groupoid.inv hβ).trans (by simp)⟩

section Comparison

variable {S M N : Type} [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace N] {P : Set M}
  {Q : Set N} {σ : C(S, P)} {σ' : C(S, Q)} {a : M} {b : N} {E : Type*} [Group E]
  {i : FundamentalGroup M a →* E} {j : FundamentalGroup N b →* E} {I : Type*} {o : I → S}
  {g : ∀ k, Path a (inclusionMap P (σ (o k)))} {d : ∀ k, Path b (inclusionMap Q (σ' (o k)))}
  {q : I → E}

/-- Loops through a piece which are homotopic there to paths of the surface. -/
theorem mem_image_pieceArcs (ho' : ∀ k l, Joined (o k) (o l) → k = l)
    (hq : ∀ k l, j (peripheral ((inclusionMap Q).comp σ') (s := o k) (d k) l) =
      q k * i (peripheral ((inclusionMap P).comp σ) (s := o k) (g k) l) * (q k)⁻¹)
    {k l : I} (h : ∀ r : FundamentalGroupoid.mk (σ (o k)) ⟶ .mk (σ (o l)),
      ∃ β : Path (o k) (o l), pathArrow (β.map σ.continuous) = r) {p : E}
    (hp : p ∈ i '' pieceArcs P (g k) (g l)) :
    q l * p * (q k)⁻¹ ∈ j '' pieceArcs Q (d k) (d l) := by
  obtain ⟨m, hm, rfl⟩ := hp
  rw [← range_arcLoop] at hm
  obtain ⟨r, rfl⟩ := hm
  obtain ⟨β, rfl⟩ := h r
  obtain rfl := ho' k l ⟨β⟩
  refine ⟨_, range_arcLoop (d k) (d k) ▸ mem_range_self (pathArrow (β.map σ'.continuous)), ?_⟩
  refine (congrArg j (arcLoop_map σ' (d k) (pathArrow β))).trans ((hq k (pathArrow β)).trans ?_)
  rw [← arcLoop_map σ (g k)]
  rfl

/-- **The path classes of two pieces correspond** if the loops through them do, so that products go
to products and loops of the surface to themselves. -/
theorem exists_arcEquiv_of_bijOn (ho : ∀ s, ∃ k, Joined (o k) s)
    (ho' : ∀ k l, Joined (o k) (o l) → k = l)
    (hP : ∀ x, Injective (FundamentalGroup.map (inclusionMap P) x))
    (hQ : ∀ x, Injective (FundamentalGroup.map (inclusionMap Q) x))
    {ψ : I → I → FundamentalGroup M a → FundamentalGroup N b}
    (hψ : ∀ k l, BijOn (ψ k l) (pieceArcs P (g k) (g l)) (pieceArcs Q (d k) (d l)))
    (hmul : ∀ k l m, ∀ x ∈ pieceArcs P (g k) (g l), ∀ y ∈ pieceArcs P (g l) (g m),
      ψ k m (y * x) = ψ l m y * ψ k l x)
    (hσ : ∀ k c, ψ k k (peripheral ((inclusionMap P).comp σ) (s := o k) (g k) c) =
      peripheral ((inclusionMap Q).comp σ') (s := o k) (d k) c) :
    ∃ φ : ArcEquiv σ σ', ∀ k l p,
      arcLoop (d k) (d l) (φ.toEquiv _ _ p) = ψ k l (arcLoop (g k) (g l) p) := by
  have hmem k l (p : FundamentalGroupoid.mk (σ (o k)) ⟶ .mk (σ (o l))) :
      arcLoop (g k) (g l) p ∈ pieceArcs P (g k) (g l) := range_arcLoop (g k) (g l) ▸ ⟨p, rfl⟩
  have hd k l : Injective (arcLoop (d k) (d l)) := arcLoop_injective (d k) (d l) (hQ _)
  have h1 k l : ∃ Φ : (FundamentalGroupoid.mk (σ (o k)) ⟶ .mk (σ (o l))) ≃
      (FundamentalGroupoid.mk (σ' (o k)) ⟶ .mk (σ' (o l))),
      ∀ p, arcLoop (d k) (d l) (Φ p) = ψ k l (arcLoop (g k) (g l) p) := by
    have h2 p := (range_arcLoop (d k) (d l)).superset ((hψ k l).mapsTo (hmem k l p))
    choose Φ hΦ using h2
    refine ⟨.ofBijective Φ ⟨fun p r h => ?_, fun r => ?_⟩, hΦ⟩
    · refine arcLoop_injective (g k) (g l) (hP _) ((hψ k l).injOn (hmem k l p) (hmem k l r) ?_)
      rw [← hΦ, ← hΦ, h]
    · obtain ⟨x, hx, hxr⟩ := (hψ k l).surjOn (range_arcLoop (d k) (d l) ▸ mem_range_self r)
      obtain ⟨p, rfl⟩ := (range_arcLoop (g k) (g l)).superset hx
      exact ⟨p, hd k l ((hΦ p).trans hxr)⟩
  choose Φ hΦ using h1
  have hcomp k l m (p : FundamentalGroupoid.mk (σ (o k)) ⟶ .mk (σ (o l)))
      (r : FundamentalGroupoid.mk (σ (o l)) ⟶ .mk (σ (o m))) :
      Φ k m (p ≫ r) = Φ k l p ≫ Φ l m r := hd k m <| by
    rw [hΦ, arcLoop_comp _ (g l), hmul k l m _ (hmem k l p) _ (hmem l m r), arcLoop_comp _ (d l),
      hΦ, hΦ]
  have hS k l (τ : FundamentalGroupoid.mk (o k) ⟶ .mk (o l)) :
      Φ k l ((FundamentalGroupoid.map σ).map τ) = (FundamentalGroupoid.map σ').map τ := by
    obtain ⟨β, -⟩ := Path.Homotopic.Quotient.mk_surjective τ
    obtain rfl := ho' k l ⟨β⟩
    refine hd k k ((hΦ k k _).trans ?_)
    rw [arcLoop_map σ (g k) τ, hσ]
    exact (arcLoop_map σ' (d k) τ).symm
  obtain ⟨φ, hφ, hφS, hφo⟩ := exists_arrowEquiv (F := FundamentalGroupoid.map σ)
    (F' := FundamentalGroupoid.map σ') (o := fun k => FundamentalGroupoid.mk (o k))
    (fun s => (ho s.as).imp fun k hk => ⟨pathArrow hk.somePath⟩) Φ hcomp hS
  exact ⟨⟨fun s t => φ (.mk s) (.mk t), fun p r => hφ _ _ _ p r, fun β => hφS _ _ (pathArrow β)⟩,
    fun k l p => (congrArg (fun e => arcLoop (d k) (d l) (e p)) (hφo k l)).trans (hΦ k l p)⟩

/-- **The path classes of two pieces correspond** if the loops through them do, by conjugation in a
group that contains both fundamental groups. -/
theorem exists_arcEquiv_of_pieceArcs (ho : ∀ s, ∃ k, Joined (o k) s)
    (ho' : ∀ k l, Joined (o k) (o l) → k = l) (hi : Injective i) (hj : Injective j)
    (hP : ∀ x, Injective (FundamentalGroup.map (inclusionMap P) x))
    (hQ : ∀ x, Injective (FundamentalGroup.map (inclusionMap Q) x))
    (hq : ∀ k l, j (peripheral ((inclusionMap Q).comp σ') (s := o k) (d k) l) =
      q k * i (peripheral ((inclusionMap P).comp σ) (s := o k) (g k) l) * (q k)⁻¹)
    (H : ∀ k l p, p ∈ i '' pieceArcs P (g k) (g l) ↔
      q l * p * (q k)⁻¹ ∈ j '' pieceArcs Q (d k) (d l)) :
    ∃ φ : ArcEquiv σ σ', ∀ k l p, j (arcLoop (d k) (d l) (φ.toEquiv _ _ p)) =
      q l * i (arcLoop (g k) (g l) p) * (q k)⁻¹ := by
  have h1 k l x (hx : x ∈ pieceArcs P (g k) (g l)) :
      ∃ y ∈ pieceArcs Q (d k) (d l), j y = q l * i x * (q k)⁻¹ := (H k l (i x)).1 ⟨x, hx, rfl⟩
  classical
  let ψ (k l : I) (x : FundamentalGroup M a) : FundamentalGroup N b :=
    if hx : x ∈ pieceArcs P (g k) (g l) then (h1 k l x hx).choose else 1
  have hψ {k l x} (hx : x ∈ pieceArcs P (g k) (g l)) :
      ψ k l x ∈ pieceArcs Q (d k) (d l) ∧ j (ψ k l x) = q l * i x * (q k)⁻¹ := by
    rw [show ψ k l x = _ from dif_pos hx]
    exact (h1 k l x hx).choose_spec
  have hmem {k l} (p : FundamentalGroupoid.mk (σ (o k)) ⟶ .mk (σ (o l))) :
      arcLoop (g k) (g l) p ∈ pieceArcs P (g k) (g l) := range_arcLoop (g k) (g l) ▸ ⟨p, rfl⟩
  refine (exists_arcEquiv_of_bijOn (ψ := ψ) (g := g) (d := d) ho ho' hP hQ
    (fun k l => ⟨fun x hx => (hψ hx).1, fun x hx y hy hxy => ?_, fun y hy => ?_⟩)
    (fun k l m x hx y hy => hj ?_) (fun k c => hj ?_)).imp fun φ hφ k l p =>
      (congrArg j (hφ k l p)).trans (hψ (hmem p)).2
  · refine hi (mul_left_cancel (mul_right_cancel ((hψ hx).2.symm.trans ?_)))
    exact (congrArg j hxy).trans (hψ hy).2
  · obtain ⟨x, hx, hxy⟩ := (H k l ((q l)⁻¹ * j y * q k)).2 ⟨y, hy, by group⟩
    refine ⟨x, hx, hj ((hψ hx).2.trans ?_)⟩
    rw [hxy]
    group
  · have hyx : y * x ∈ pieceArcs P (g k) (g m) := by
      rw [← range_arcLoop] at hx hy
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨r, rfl⟩ := hy
      exact arcLoop_comp (g k) (g l) (g m) p r ▸ hmem _
    rw [map_mul, (hψ hyx).2, (hψ hx).2, (hψ hy).2, map_mul]
    group
  · exact (hψ (arcLoop_map σ (g k) c ▸ hmem _)).2.trans (hq k c).symm

end Comparison

end UniversalPairing
