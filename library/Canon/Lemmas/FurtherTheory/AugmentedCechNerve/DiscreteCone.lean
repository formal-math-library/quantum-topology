import Canon.Lemmas.FurtherTheory.AugmentedCechNerve.Collapse
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.FreeSections.DiscreteRim
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion

/-!
# Colimit cones on discrete diagrams from colimit cocones

Let `K` be a thin category whose arrows are loops.  A cone on `K` in a quasicategory restricts
along the legs to a cocone on `nerve K`.  If this is a colimit cocone, the cone is a colimit cone
over a point: a map on a rim gives cones over the boundary of a simplex, these extend, and the
extension gives fillers of the horns at the objects of `K` with one common face (Lurie, *Higher
topos theory*, Proposition 4.2.1.2).

## Main results

* `FurtherTheory.AugmentedCechNerve.isColimitOver_of_isColimitCocone_legs`: colimit cones over
  a point.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.NerveCone

noncomputable section

namespace FurtherTheory.AugmentedCechNerve

variable {K : Type u} [Category.{v} K] (hK : ∀ {k k' : K}, (k ⟶ k') → k = k')

/-- The images of a face under two equal maps of a family. -/
theorem app_map_of_eq {X Y : SSet.{w}} {ι : Type*} (φ : ι → (X ⟶ Y)) {k k' : ι} (e : k' = k)
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (y : X.obj d) :
    (φ k').app d' (X.map θ y) = Y.map θ ((φ k).app d y) := by
  subst e
  exact NatTrans.naturality_apply (φ k') θ y

/-- The cones at the objects of `K`, as one map. -/
def legs (n : ℕ) : nerve K ⊗ Δ[n + 1] ⟶ nerve (Join K (Fin (n + 1))) where
  app d := ↾fun x =>
    (FreeSections.coneSimplex ((x.1 : ComposableArrows K d.unop.len).obj 0) n).app d x.2
  naturality d _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    app_map_of_eq (fun k => FreeSections.coneSimplex k n)
      (hK ((x.1 : ComposableArrows K d.unop.len).map
        (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))).symm θ x.2

/-- The vertex of a cone. -/
abbrev apex : (nerve (Join K (Fin 1))) _⦋0⦌ := nerveEquiv.symm (Join.right 0)

/-- The chain of the right part. -/
abbrev rightPart (r : ℕ) : (Δ[r] : SSet.{max u v}) ⟶ nerve (Join K (Fin (r + 1))) :=
  SSet.yonedaEquiv.symm (Join.inclRight K (Fin (r + 1)) : ComposableArrows _ r)

variable [Quiver.IsThin K]

/-- Chains of `K ⋆ [r]` with the same objects are equal. -/
theorem join_chain_ext {r d : ℕ} {x y : ComposableArrows (Join K (Fin (r + 1))) d}
    (h : ∀ i, x.obj i = y.obj i) : x = y := by
  refine CategoryTheory.Functor.ext h fun i j f => ?_
  have hs : ∀ a b : Join K (Fin (r + 1)), Subsingleton (a ⟶ b) := fun a b => ⟨fun f g => by
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg ULift.up (Subsingleton.elim f.down g.down)
    · exact Subsingleton.elim (α := PUnit) f g
    · exact (Join.false_of_right_to_left f).elim
    · exact congrArg ULift.up (Subsingleton.elim f.down g.down)⟩
  exact (hs _ _).elim _ _

/-- The position of a chain in the right part, with `0` on `K`. -/
def positionMap (r : ℕ) : nerve (Join K (Fin (r + 1))) ⟶ Δ[r] where
  app d := ↾fun x => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ((x : ComposableArrows (Join K (Fin (r + 1))) d.unop.len) ⋙ position K r).toOrderHom)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

include hK in
/-- **A cone on a discrete diagram whose legs are a colimit cocone is a colimit cone over a
point.** -/
theorem isColimitOver_of_isColimitCocone_legs {C T : SSet.{max u v}} [Quasicategory C]
    (hT : IsTerminal T) (p : C ⟶ T) {F : nerve (Join K (Fin 1)) ⟶ C}
    (hF : IsColimitCocone (legs hK 0 ≫ F) (F.app _ apex)) : IsColimitOver p F := by
  intro r f w₀ _ hf
  suffices h : ∃ G : nerve (Join K (Fin (r + 2))) ⟶ C, (rim K (r + 1)).ι ≫ G = f by
    obtain ⟨G, hG⟩ := h
    exact ⟨G, hG, hT.hom_ext _ _⟩
  subst hf
  let D : (Δ[r + 1] : SSet.{max u v}).Subcomplex := ∂Δ[r + 1]
  have hD : ∀ {d} (s : (D : SSet.{max u v}).obj d), ∃ l, ∀ i, stdSimplex.asOrderHom s.1 i ≠ l :=
    fun s => (not_forall.1 s.2).imp fun l hl i h => hl ⟨i, h⟩
  have hrim : ∀ (k : K) {d} (y : (Δ[r + 2] : SSet.{max u v}).obj d),
      y ∈ (Λ[r + 2, 0] : (Δ[r + 2] : SSet.{max u v}).Subcomplex).obj d →
        (FreeSections.coneSimplex k (r + 1)).app d y ∈ (rim K (r + 1)).obj d := fun k d y hy =>
    (FreeSections.mem_rim_iff _).2 ((congrArg (fun z => z ∈ (Λ[r + 2, 0] :
      (Δ[r + 2] : SSet.{max u v}).Subcomplex).obj d)
        (FreeSections.collapse_coneSimplex k y)).mpr hy)
  have hbot : ∀ {d} (y : (Δ[r + 1] : SSet.{max u v}).obj d) (s : (Δ[1] : SSet.{max u v}).obj d),
      (∀ i, stdSimplex.asOrderHom s i = 0) →
      (collapseEnd r).app d (y, s) ∈
        (Λ[r + 2, 0] : (Δ[r + 2] : SSet.{max u v}).Subcomplex).obj d := by
    rintro ⟨⟨m⟩⟩ y s hs
    refine (mem_horn_iff_notMem_range _ _).2 ⟨1, one_ne_zero, fun ⟨i, hi⟩ => ?_⟩
    change (if stdSimplex.asOrderHom s i = 0 then (0 : Fin (r + 3)) else _) = 1 at hi
    rw [if_pos (hs i)] at hi
    exact zero_ne_one hi
  have hmiss : ∀ {d} (y : (D : SSet.{max u v}).obj d) (s : (Δ[1] : SSet.{max u v}).obj d),
      (collapseEnd r).app d (y.1, s) ∈
        (Λ[r + 2, 0] : (Δ[r + 2] : SSet.{max u v}).Subcomplex).obj d := by
    rintro ⟨⟨m⟩⟩ y s
    obtain ⟨l, hl⟩ := hD y
    refine (mem_horn_iff_notMem_range _ _).2 ⟨l.succ, Fin.succ_ne_zero l, fun ⟨i, hi⟩ => ?_⟩
    change (if stdSimplex.asOrderHom s i = 0 then (0 : Fin (r + 3))
      else (stdSimplex.asOrderHom y.1 i).succ) = l.succ at hi
    split_ifs at hi
    · exact Fin.succ_ne_zero l hi.symm
    · exact hl i (Fin.succ_injective _ hi)
  -- the cones over the boundary
  let G₀ : (nerve K ⊗ (D : SSet.{max u v})) ⊗ Δ[1] ⟶ (rim K (r + 1) : SSet.{max u v}) :=
    Subcomplex.lift ((nerve K ◁ D.ι) ▷ Δ[1] ≫
      lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ collapseEnd r) ≫
        legs hK (r + 1)) (by
      rintro d _ ⟨⟨⟨σ, y⟩, s⟩, rfl⟩
      exact hrim _ _ (hmiss y s))
  let a₀ : nerve K ⊗ Δ[r + 1] ⟶ (rim K (r + 1) : SSet.{max u v}) :=
    Subcomplex.lift (lift (fst _ _)
      (lift (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ collapseEnd r) ≫
        legs hK (r + 1)) (by
      rintro d _ ⟨⟨σ, y⟩, rfl⟩
      exact hrim _ _ (hbot y _ fun _ => rfl))
  let v₀ : (D : SSet.{max u v}) ⟶ (rim K (r + 1) : SSet.{max u v}) :=
    Subcomplex.lift (D.ι ≫ rightPart (r + 1)) (by
      rintro d _ ⟨y, rfl⟩
      obtain ⟨l, hl⟩ := hD y
      exact ⟨l, fun i hi => hl i (Join.right.inj hi)⟩)
  obtain ⟨Φ, w, hΦG, hwv, hΦ₀, hΦ₁⟩ := exists_cone_extension (a₀ ≫ f) (G₀ ≫ f) (v₀ ≫ f)
    (by
      ext d ⟨σ, y⟩
      rfl)
    (by
      ext d ⟨σ, y⟩
      refine congrArg (f.app d) (Subtype.ext (join_chain_ext fun i => ?_))
      change (FreeSections.coneFunctor ((σ : ComposableArrows K d.unop.len).obj 0) (r + 1)).obj
        (if (1 : Fin 2) = 0 then (0 : Fin (r + 3)) else (stdSimplex.asOrderHom y.1 i).succ) =
          Join.right (stdSimplex.asOrderHom y.1 i)
      rw [if_neg (by decide)]
      rfl)
    (by
      refine Eq.mp (congrArg₂ IsColimitCocone ?_ ?_) hF
      · ext d ⟨σ, s⟩
        refine congrArg (f.app d) (Subtype.ext (join_chain_ext fun i => ?_))
        change (inclZero K (r + 1)).obj ((FreeSections.coneFunctor _ 0).obj
          (stdSimplex.asOrderHom s i)) = (FreeSections.coneFunctor _ (r + 1)).obj
            (if stdSimplex.asOrderHom s i = 0 then (0 : Fin (r + 3)) else (0 : Fin (r + 2)).succ)
        generalize stdSimplex.asOrderHom s i = e
        fin_cases e <;> rfl
      · exact congrArg (f.app _) (Subtype.ext (join_chain_ext fun i => rfl)))
  have hw : ∀ {d} (y : (D : SSet.{max u v}).obj d), w.app d y.1 = f.app d (v₀.app d y) :=
    fun {d} y => congrArg (fun φ : (D : SSet.{max u v}) ⟶ C => φ.app d y) hwv
  rcases isEmpty_or_nonempty K with hK₀ | hK₀
  · refine ⟨positionMap (r + 1) ≫ w, ?_⟩
    ext ⟨⟨m⟩⟩ ⟨x, hx⟩
    have hpos : ∀ z : Join K (Fin (r + 2)), Join.right ((position K (r + 1)).obj z) = z := by
      rintro (k | i)
      · exact isEmptyElim k
      · rfl
    obtain ⟨l, hl⟩ := id hx
    let y : (D : SSet.{max u v}).obj (op ⦋m⦌) := ⟨(positionMap (r + 1)).app _ x,
      mem_boundary_of_ne l fun i hi => hl i ((hpos _).symm.trans (congrArg Join.right hi))⟩
    refine (hw y).trans (congrArg (f.app _) (Subtype.ext (join_chain_ext fun i => ?_)))
    exact hpos _
  -- the fillers at the objects
  have hex : ∀ k : K, ∃ g : Δ[r + 2] ⟶ C,
      (Λ[r + 2, 0] : (Δ[r + 2] : SSet.{max u v}).Subcomplex).ι ≫ g =
          FreeSections.rimPart k (r + 1) ≫ f ∧
        stdSimplex.δ 0 ≫ g = w := by
    intro k
    obtain ⟨g, hg, hg₀⟩ := exists_horn_filler_of_cylinder
      (h := FreeSections.rimPart k (r + 1) ≫ f)
      (F := (lift (SSet.const (nerveEquiv.symm k)) (𝟙 Δ[r + 1]) ▷ Δ[1]) ≫ Φ) fun d x hx hx' => by
        obtain ⟨y, s⟩ := x
        rcases hx' with hy | hs
        · refine (congrArg (fun φ : (nerve K ⊗ (D : SSet.{max u v})) ⊗ Δ[1] ⟶ C => φ.app d
            ((_, ⟨y, hy⟩), s)) hΦG).trans ?_
          exact congrArg (f.app d) (Subtype.ext (join_chain_ext fun i => rfl))
        · obtain rfl : s = endSimplex d 0 := stdSimplex.ext _ _ fun i => hs i
          refine (congrArg (fun φ : nerve K ⊗ Δ[r + 1] ⟶ C => φ.app d (_, y)) hΦ₀).trans ?_
          exact congrArg (f.app d) (Subtype.ext (join_chain_ext fun i => rfl))
    refine ⟨g, hg, hg₀.trans ?_⟩
    ext d y
    exact congrArg (fun φ : nerve K ⊗ Δ[r + 1] ⟶ C => φ.app d
      ((SSet.const (nerveEquiv.symm k) : Δ[r + 1] ⟶ nerve K).app d y, y)) hΦ₁
  choose g hg hg₀ using hex
  obtain ⟨G, hG⟩ := FreeSections.exists_join_desc hK g fun k k' =>
    (hg₀ k).trans (hg₀ k').symm
  refine ⟨G, FreeSections.rim_hom_ext hK fun k => ?_⟩
  rw [← Category.assoc, FreeSections.rimPart_ι, Category.assoc, hG, hg]

end FurtherTheory.AugmentedCechNerve
