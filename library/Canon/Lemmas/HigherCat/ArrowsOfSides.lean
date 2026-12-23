import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.ProductArrows
import Canon.Lemmas.HigherCat.ConnectedLegsComponents
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.HoPullbackSquares
import Canon.Lemmas.HigherCat.HoPullbackTwoSteps
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.HomSpaceSegal

/-!
# Arrows of a homotopy pullback of simplicial spaces

An arrow of the homotopy category of a homotopy pullback of simplicial spaces has an image in each
of the two sides. Over a base that is constant up to homotopy the ends of the arrow and these two
images determine it, as soon as the loops of the corner at one of the ends are determined by their
images. That is so at a point whose image in one side is a value of a section of the map from that
side to the base.

## Main definitions and results

* `HigherCat.HasLoopsOfSides`: loops of a corner are determined by their images in the sides.
* `HigherCat.hasLoopsOfSides_of_section`: this holds at the values of a section.
* `HigherCat.hoArrow_eq_of_sides`: arrows with the same ends and the same images are equal.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat

variable {R R' B B' : SSet.{u}} [SSet.KanComplex R] [SSet.KanComplex R'] [SSet.KanComplex B]
  [SSet.KanComplex B']

/-- A loop of the point has the class of the identity. -/
theorem hom_eq_id_of_point {s : (Δ[0] : SSet.{u}) _⦋0⦌} (β : hoVertex s ⟶ hoVertex s) :
    β = 𝟙 (hoVertex s) := by
  have := kanComplex_stdSimplex_zero.{u}
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq β
  exact edgeHom_of_point e

/-- A functor that is injective on the automorphisms of an object is injective on the morphisms to
it from another one, if these are invertible. -/
theorem eq_of_map_eq_of_loops {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {x y : C}
    (h : ∀ m : y ⟶ y, F.map m = 𝟙 _ → m = 𝟙 _) (p p' : x ⟶ y) [IsIso p']
    (e : F.map p = F.map p') : p = p' := by
  have hm := h (inv p' ≫ p) (by rw [F.map_comp, e, ← F.map_comp, IsIso.inv_hom_id, F.map_id])
  rw [IsIso.inv_comp_eq, Category.comp_id] at hm
  exact hm

/-- Along a map that is injective on the classes of loops at a point, the components of a homotopy
fibre over the point are determined by their images. -/
theorem injective_mapπ₀_hoPullback_map_base (q : R ⟶ B) (b : B ⟶ B') (y : Δ[0] ⟶ B)
    (h : ∀ m : hoVertex (SSet.yonedaEquiv y) ⟶ hoVertex (SSet.yonedaEquiv y),
      (hoMap b).map m = 𝟙 _ → m = 𝟙 _) :
    Function.Injective (SSet.mapπ₀ (hoPullback.map (f := q) (g := y) (f' := q ≫ b) (g' := y ≫ b)
      (𝟙 R) (𝟙 _) b (Category.id_comp _).symm (Category.id_comp _).symm)) := by
  have := kanComplex_stdSimplex_zero.{u}
  intro s s' hs
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective s
  obtain ⟨v', rfl⟩ := SSet.π₀.mk_surjective s'
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hs
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 Δ[0])
  set M := hoPullback.map (f := q) (g := y) (f' := q ≫ b) (g' := y ≫ b)
    (𝟙 R) (𝟙 _) b (Category.id_comp _).symm (Category.id_comp _).symm
  have hf : ∀ w : (hoPullback q y) _⦋0⦌, (hoPullback.fst (q ≫ b) (y ≫ b)).app _ (M.app _ w) =
      (hoPullback.fst q y).app _ w := fun w =>
    congrArg (fun k => k.app (op ⦋0⦌) w) (hoPullback.map_fst (𝟙 R) (𝟙 _) b
      (Category.id_comp (q ≫ b)).symm (Category.id_comp (y ≫ b)).symm)
  obtain ⟨α, β, hαβ⟩ := (π₀_mk_eq_iff_pathClass (hf v) (eq_of_point _ o) (hf v')
    (eq_of_point _ o)).1 hs
  let P : ∀ w : (hoPullback q y) _⦋0⦌, hoVertex (q.app _ ((hoPullback.fst q y).app _ w)) ⟶
      hoVertex (SSet.yonedaEquiv y) := fun w => pathClass w rfl (eq_of_point _ o)
  have hp : ∀ w : (hoPullback q y) _⦋0⦌, pathClass (M.app _ w) (hf w) (eq_of_point _ o) =
      (hoMap b).map (P w) := fun w => by
    have e := pathClass_map (v := w) (𝟙 R) (𝟙 _) b (Category.id_comp (q ≫ b)).symm
      (Category.id_comp (y ≫ b)).symm rfl (eq_of_point _ o) (hf w) (eq_of_point _ o)
    refine e.trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  obtain rfl : β = 𝟙 _ := hom_eq_id_of_point β
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq α
  let E : hoVertex (q.app _ ((hoPullback.fst q y).app _ v)) ⟶
      hoVertex (q.app _ ((hoPullback.fst q y).app _ v')) := edgeHom (e.map q)
  have hb : (hoMap b).map (P v) = (hoMap b).map (E ≫ P v') := by
    rw [Functor.map_comp, ← hp v, ← hp v']
    exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (hoMap_id (y ≫ b) o).symm).trans hαβ)
  have : IsIso (E ≫ P v') := isIso_of_kanComplex _
  have hm : P v = E ≫ P v' := eq_of_map_eq_of_loops (hoMap b) h _ _ hb
  refine (π₀_mk_eq_iff_pathClass rfl (eq_of_point _ o) rfl (eq_of_point _ o)).2
    ⟨edgeHom e, 𝟙 _, ?_⟩
  rw [hoMap_id]
  exact (Category.comp_id _).trans hm

/-- A map of homotopy fibres over a point is injective on components when it is a weak equivalence
on the total space and injective on the classes of loops of the base at the point. -/
theorem injective_mapπ₀_hoPullback_map_of_loops {q : R ⟶ B} {q' : R' ⟶ B'} {r : R ⟶ R'} {b : B ⟶ B'}
    (hr : IsWeakEquivalence r) (w : q ≫ b = r ≫ q') {y : Δ[0] ⟶ B} {y' : Δ[0] ⟶ B'}
    (hy : y ≫ b = 𝟙 _ ≫ y')
    (h : ∀ m : hoVertex (SSet.yonedaEquiv y) ⟶ hoVertex (SSet.yonedaEquiv y),
      (hoMap b).map m = 𝟙 _ → m = 𝟙 _) :
    Function.Injective (SSet.mapπ₀ (hoPullback.map r (𝟙 _) b w hy)) := by
  have := kanComplex_stdSimplex_zero.{u}
  obtain rfl : y' = y ≫ b := (Category.id_comp _).symm.trans hy.symm
  have e : hoPullback.map r (𝟙 _) b w hy =
      hoPullback.map (f := q) (g := y) (f' := q ≫ b) (g' := y ≫ b) (𝟙 R) (𝟙 _) b
        (Category.id_comp _).symm (Category.id_comp _).symm ≫
      hoPullback.map (f := q ≫ b) (g := y ≫ b) (f' := q') (g' := y ≫ b) r (𝟙 _) (𝟙 B')
        (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]) := by
    rw [hoPullback.map_comp]
    exact hoPullback.map_congr _ _ (Category.id_comp _).symm (Category.id_comp _).symm
      (Category.comp_id _).symm
  intro s s' hs
  rw [e, SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply] at hs
  exact injective_mapπ₀_hoPullback_map_base q b y h
    ((isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hr (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) _ _).bijective_mapπ₀.1 hs)

/-- The same for the homotopy fibres of a map to a product of two copies of the base, when the map
of homotopy fibres of its second component is a weak equivalence. -/
theorem injective_mapπ₀_hoPullback_map_lift {E E' : SSet.{u}} [SSet.KanComplex E]
    [SSet.KanComplex E'] {t v : E ⟶ B} {t' v' : E' ⟶ B'} {e : E ⟶ E'} {b : B ⟶ B'}
    (ht : t ≫ b = e ≫ t') (hv : v ≫ b = e ≫ v') {y x : Δ[0] ⟶ B} {y' x' : Δ[0] ⟶ B'}
    (hy : y ≫ b = 𝟙 _ ≫ y') (hx : x ≫ b = 𝟙 _ ≫ x')
    (hr : IsWeakEquivalence (hoPullback.map e (𝟙 _) b hv hx))
    (h : ∀ m : hoVertex (SSet.yonedaEquiv y) ⟶ hoVertex (SSet.yonedaEquiv y),
      (hoMap b).map m = 𝟙 _ → m = 𝟙 _)
    (w : lift t v ≫ (b ⊗ₘ b) = e ≫ lift t' v') (w' : lift y x ≫ (b ⊗ₘ b) = 𝟙 _ ≫ lift y' x') :
    Function.Injective (SSet.mapπ₀ (hoPullback.map e (𝟙 _) (b ⊗ₘ b) w w')) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_hoPullback v x
  have := kanComplex_hoPullback v' x'
  have := isIso_lift_id_stdSimplex_zero.{u}
  have := kanComplex_tensor (Δ[0] : SSet.{u}) Δ[0]
  have := kanComplex_tensor B B
  let D := hoPullback.map (f := lift t v) (g := lift y x) (f' := lift t v) (g' := y ⊗ₘ x) (𝟙 E)
    (lift (𝟙 _) (𝟙 _)) (𝟙 _) (by simp) (by simp)
  have hD : IsWeakEquivalence D :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_of_isIso _) (isWeakEquivalence_id _) _ _
  let D' := hoPullback.map (f := lift t' v') (g := lift y' x') (f' := lift t' v') (g' := y' ⊗ₘ x')
    (𝟙 E') (lift (𝟙 _) (𝟙 _)) (𝟙 _) (by simp) (by simp)
  have key := map_hoPullbackTwoSteps ht hv hy hx
  have hF := injective_mapπ₀_hoPullback_map_of_loops hr
    (show (hoPullback.fst v x ≫ t) ≫ b = hoPullback.map e (𝟙 _) b hv hx ≫ hoPullback.fst v' x' ≫ t'
      by rw [Category.assoc, ht, hoPullback.map_fst_assoc]) hy h
  have comm : hoPullback.map e (𝟙 _) (b ⊗ₘ b) w w' ≫ D' ≫ (hoPullbackTwoSteps t' v' y' x').inv =
      D ≫ (hoPullbackTwoSteps t v y x).inv ≫ hoPullback.map (hoPullback.map e (𝟙 _) b hv hx) (𝟙 _) b
        (by rw [Category.assoc, ht, hoPullback.map_fst_assoc]) hy := by
    rw [← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Category.assoc, Category.assoc, key,
      Iso.inv_hom_id_assoc, hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ (by simp) (by simp) (by simp)
  intro s s' hs
  apply hD.bijective_mapπ₀.1
  apply (isWeakEquivalence_of_isIso (hoPullbackTwoSteps t v y x).inv).bijective_mapπ₀.1
  apply hF
  have := congrArg (SSet.mapπ₀ (D' ≫ (hoPullbackTwoSteps t' v' y' x').inv)) hs
  simp only [← SSet.mapπ₀_comp_apply] at this ⊢
  rw [comm] at this
  exact this

section Ends

variable {A B C : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex C]

omit [SSet.KanComplex A] in
/-- A map with a section through a vertex is surjective on the classes of loops there. -/
theorem exists_hoMap_map_eq {a : A ⟶ C} (σ : C ⟶ A) (hσ : σ ≫ a = 𝟙 C) {x : A _⦋0⦌}
    (hx : σ.app _ (a.app _ x) = x) (n : hoVertex (a.app _ x) ⟶ hoVertex (a.app _ x)) :
    ∃ m : hoVertex x ⟶ hoVertex x, (hoMap a).map m = n := by
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq n
  exact ⟨edgeHom ((e.map σ).ofEq hx hx), congrArg edgeHom (SSet.Edge.ext
    (congrArg (fun k => k.app (op ⦋1⦌) e.edge) hσ))⟩

variable {a : A ⟶ C} {b : B ⟶ C}

/-- Two points of a homotopy fibre product are in one component when their ends are, and one of the
two maps is surjective on the classes of loops at the end of the second. -/
theorem π₀_mk_eq_of_ends {v v' : (hoPullback a b) _⦋0⦌} {x : A _⦋0⦌} {y : B _⦋0⦌}
    (hx : (hoPullback.fst a b).app _ v' = x) (hy : (hoPullback.snd a b).app _ v' = y)
    (h₁ : SSet.π₀.mk ((hoPullback.fst a b).app _ v) = SSet.π₀.mk x)
    (h₂ : SSet.π₀.mk ((hoPullback.snd a b).app _ v) = SSet.π₀.mk y)
    (h : (∀ n : hoVertex (a.app _ x) ⟶ hoVertex (a.app _ x),
        ∃ m : hoVertex x ⟶ hoVertex x, (hoMap a).map m = n) ∨
      ∀ n : hoVertex (b.app _ y) ⟶ hoVertex (b.app _ y),
        ∃ m : hoVertex y ⟶ hoVertex y, (hoMap b).map m = n) :
    SSet.π₀.mk v = SSet.π₀.mk v' := by
  obtain ⟨e₁⟩ := nonempty_edge_of_π₀_mk_eq A h₁
  obtain ⟨e₂⟩ := nonempty_edge_of_π₀_mk_eq B h₂
  let p := pathClass v rfl rfl
  let p' := pathClass v' hx hy
  let α := edgeHom (e₁.map a)
  let β := edgeHom (e₂.map b)
  have := isIso_of_kanComplex p
  have := isIso_of_kanComplex p'
  have := isIso_of_kanComplex α
  have := isIso_of_kanComplex β
  rw [π₀_mk_eq_iff_pathClass rfl rfl hx hy]
  obtain h | h := h
  · obtain ⟨m, hm⟩ := h (inv α ≫ p ≫ β ≫ inv p')
    refine ⟨edgeHom e₁ ≫ m, edgeHom e₂, ?_⟩
    rw [Functor.map_comp, hm]
    change p ≫ β = (α ≫ inv α ≫ p ≫ β ≫ inv p') ≫ p'
    simp
  · obtain ⟨m, hm⟩ := h (inv β ≫ inv p ≫ α ≫ p')
    refine ⟨edgeHom e₁, edgeHom e₂ ≫ m, ?_⟩
    rw [Functor.map_comp, hm]
    change p ≫ β ≫ inv β ≫ inv p ≫ α ≫ p' = α ≫ p'
    simp

end Ends

/-- Maps take constant loops to constant loops. -/
theorem map_constLoop {X Y : SSet.{u}} (f : X ⟶ Y) {x : Δ[0] ⟶ X} {x' : Δ[0] ⟶ Y}
    (h : x ≫ f = 𝟙 _ ≫ x') :
    (hoPullback.map (𝟙 _) (𝟙 _) f h h).app _ (constLoop x) = constLoop x' := by
  rw [constLoop, ← SSet.yonedaEquiv_comp, hoPullback.lift_map]
  exact congrArg _ (hoPullback.lift_congr _ (Category.comp_id _) (Category.comp_id _))

/-- A map with a section through a point is surjective on the classes of loops of its loops at the
constant one. -/
theorem exists_hoMap_map_loops_eq {A C : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex C]
    {f : A ⟶ C} {x : Δ[0] ⟶ A} {c : Δ[0] ⟶ C} (hx : x ≫ f = 𝟙 _ ≫ c) (σ : C ⟶ A)
    (hσ : σ ≫ f = 𝟙 C) (hc : c ≫ σ = 𝟙 _ ≫ x)
    (n : hoVertex ((hoPullback.map (𝟙 _) (𝟙 _) f hx hx).app _ (constLoop x)) ⟶
      hoVertex ((hoPullback.map (𝟙 _) (𝟙 _) f hx hx).app _ (constLoop x))) :
    ∃ m : hoVertex (constLoop x) ⟶ hoVertex (constLoop x),
      (hoMap (hoPullback.map (𝟙 _) (𝟙 _) f hx hx)).map m = n := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_hoPullback c c
  refine exists_hoMap_map_eq (hoPullback.map (𝟙 _) (𝟙 _) σ hc hc) ?_ ?_ n
  · rw [hoPullback.map_comp]
    exact (hoPullback.map_congr _ _ (Category.comp_id _) (Category.comp_id _) hσ).trans
      (hoPullback.map_id _ _)
  · rw [map_constLoop, map_constLoop]

/-- The loops of the corner of a square at a vertex are determined by their images in the sides. -/
def HasLoopsOfSides {P A B : SSet.{u}} (a : P ⟶ A) (b : P ⟶ B) (z : P _⦋0⦌) : Prop :=
  ∀ m : hoVertex z ⟶ hoVertex z, (hoMap a).map m = 𝟙 _ → (hoMap b).map m = 𝟙 _ → m = 𝟙 _

/-- **Loops of a homotopy pullback.** When one of the two maps to the base has a section through the
image of a point, the classes of loops of the corner at the point are determined by their images. -/
theorem hasLoopsOfSides_of_section {P A B C : SSet.{u}} [SSet.KanComplex P] [SSet.KanComplex A]
    [SSet.KanComplex B] [SSet.KanComplex C] {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (h : IsHomotopyPullback a b f g) {z : P _⦋0⦌} {c : C _⦋0⦌}
    (hz : (∃ σ : C ⟶ A, σ ≫ f = 𝟙 C ∧ σ.app _ c = a.app _ z) ∨
      ∃ σ : C ⟶ B, σ ≫ g = 𝟙 C ∧ σ.app _ c = b.app _ z) : HasLoopsOfSides a b z := by
  have := kanComplex_stdSimplex_zero.{u}
  let y : Δ[0] ⟶ P := SSet.const z
  have key : ∀ {Q : SSet.{u}} (k : P ⟶ Q) (l : Q ⟶ C) (σ : C ⟶ Q), σ ≫ l = 𝟙 C →
      σ.app _ c = k.app _ z → (y ≫ k ≫ l) ≫ σ = y ≫ k := fun k l σ hσ e => by
    have hy : y ≫ k = SSet.const c ≫ σ := by rw [SSet.const_comp, SSet.const_comp, e]
    rw [reassoc_of% hy, hσ, Category.comp_id, hy]
  suffices H : HasLoopsOfSides a b (SSet.yonedaEquiv y) by rwa [SSet.yonedaEquiv_const] at H
  intro m ha hb
  let i := 𝟙 (Δ[0] : SSet.{u})
  have hi : IsHomotopyPullback i i i i := isHomotopyPullback_id_left _
  have hf : (y ≫ a) ≫ f = i ≫ y ≫ a ≫ f := by simp [i]
  have hg : (y ≫ b) ≫ g = i ≫ y ≫ a ≫ f := by simp [i, h.w]
  have sq := IsHomotopyPullback.hoPullback_map hi hi h (f := y) (g := y)
    (Category.id_comp _).symm (Category.id_comp _).symm hf hg
    (Category.id_comp _).symm (Category.id_comp _).symm hf hg
  have := kanComplex_hoPullback (y ≫ a) (y ≫ a)
  have := kanComplex_hoPullback (y ≫ b) (y ≫ b)
  have := kanComplex_hoPullback (y ≫ a ≫ f) (y ≫ a ≫ f)
  obtain ⟨v, rfl⟩ := exists_loopClass_eq m
  rw [← loopClass_constLoop y]
  have hv : ∀ {Q : SSet.{u}} [SSet.KanComplex Q] (k : P ⟶ Q),
      (hoMap k).map (loopClass v) = 𝟙 _ →
      SSet.π₀.mk ((pathsMap k y y).app _ v) = SSet.π₀.mk (constLoop (y ≫ k)) := fun k hk =>
    π₀_mk_eq_of_loopClass_eq (by rw [loopClass_pathsMap, loopClass_constLoop]; exact hk)
  have hc : ∀ {Q : SSet.{u}} (k : P ⟶ Q),
      (pathsMap k y y).app _ (constLoop y) = constLoop (y ≫ k) := fun k =>
    map_constLoop k (Category.id_comp _).symm
  have h₁ : ∀ w : (hoPullback y y) _⦋0⦌, (hoPullback.fst _ _).app _
      ((hoPullback.lift sq.w).app _ w) = (pathsMap a y y).app _ w := fun w =>
    congrArg (fun k => k.app (op ⦋0⦌) w) (hoPullback.lift_fst sq.w)
  have h₂ : ∀ w : (hoPullback y y) _⦋0⦌, (hoPullback.snd _ _).app _
      ((hoPullback.lift sq.w).app _ w) = (pathsMap b y y).app _ w := fun w =>
    congrArg (fun k => k.app (op ⦋0⦌) w) (hoPullback.lift_snd sq.w)
  have hl : SSet.π₀.mk v = SSet.π₀.mk (constLoop y) := by
    refine sq.isWeakEquivalence_lift.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine π₀_mk_eq_of_ends (x := constLoop (y ≫ a)) (y := constLoop (y ≫ b)) ((h₁ _).trans (hc a))
      ((h₂ _).trans (hc b)) ((congrArg _ (h₁ v)).trans (hv a ha))
      ((congrArg _ (h₂ v)).trans (hv b hb)) (hz.imp ?_ ?_)
    · rintro ⟨σ, hσ, e⟩
      exact exists_hoMap_map_loops_eq hf σ hσ ((key a f σ hσ e).trans (Category.id_comp _).symm)
    · rintro ⟨σ, hσ, e⟩
      refine exists_hoMap_map_loops_eq hg σ hσ ?_
      rw [h.w]
      exact (key b g σ hσ e).trans (Category.id_comp _).symm
  exact congrArg (π₀LoopClass y y) hl

/-- **Homotopy fibres of a homotopy pullback.** Let two homotopy pullback squares be joined by maps
`v`, of which that of the bases is a weak equivalence. Then the homotopy fibres of `v` at a point
of the corner and at its image in the product of the sides are weakly equivalent. -/
theorem isWeakEquivalence_hoPullback_map_of_squares
    {P₁ P₀ Q₁ Q₀ A₁ A₀ B₁ B₀ C₁ C₀ : SSet.{u}} [SSet.KanComplex P₁] [SSet.KanComplex P₀]
    [SSet.KanComplex A₁] [SSet.KanComplex A₀] [SSet.KanComplex B₁] [SSet.KanComplex B₀]
    [SSet.KanComplex C₁] [SSet.KanComplex C₀] {vP : P₁ ⟶ P₀} {vQ : Q₁ ⟶ Q₀} {vA : A₁ ⟶ A₀}
    {vB : B₁ ⟶ B₀} {vC : C₁ ⟶ C₀} {e₁ : P₁ ⟶ Q₁} {e₀ : P₀ ⟶ Q₀} {p₁ : Q₁ ⟶ A₁} {q₁ : Q₁ ⟶ B₁}
    {p₀ : Q₀ ⟶ A₀} {q₀ : Q₀ ⟶ B₀} {f₁ : A₁ ⟶ C₁} {g₁ : B₁ ⟶ C₁} {f₀ : A₀ ⟶ C₀} {g₀ : B₀ ⟶ C₀}
    (h₁ : IsHomotopyPullback (e₁ ≫ p₁) (e₁ ≫ q₁) f₁ g₁)
    (h₀ : IsHomotopyPullback (e₀ ≫ p₀) (e₀ ≫ q₀) f₀ g₀)
    (i₁ : IsIso (lift p₁ q₁)) (i₀ : IsIso (lift p₀ q₀)) (he : vP ≫ e₀ = e₁ ≫ vQ)
    (hp : vQ ≫ p₀ = p₁ ≫ vA) (hq : vQ ≫ q₀ = q₁ ≫ vB) (hf : vA ≫ f₀ = f₁ ≫ vC)
    (hg : vB ≫ g₀ = g₁ ≫ vC) (hC : IsWeakEquivalence vC) {x : Δ[0] ⟶ P₀} {x' : Δ[0] ⟶ Q₀}
    (hx : x ≫ e₀ = 𝟙 _ ≫ x') : IsWeakEquivalence (hoPullback.map e₁ (𝟙 _) e₀ he hx) := by
  have := kanComplex_stdSimplex_zero.{u}
  obtain rfl : x' = x ≫ e₀ := (Category.id_comp _).symm.trans hx.symm
  let i := 𝟙 (Δ[0] : SSet.{u})
  have hi : IsHomotopyPullback i i i i := isHomotopyPullback_id_left _
  have hxf : (x ≫ e₀ ≫ p₀) ≫ f₀ = i ≫ x ≫ e₀ ≫ p₀ ≫ f₀ := by simp [i]
  have hxg : (x ≫ e₀ ≫ q₀) ≫ g₀ = i ≫ x ≫ e₀ ≫ p₀ ≫ f₀ := by
    simpa [i] using congrArg (x ≫ ·) h₀.w.symm
  have sq := IsHomotopyPullback.hoPullback_map h₁ hi h₀ (f := vP) (g := x) (g₀ := _)
    (by rw [← Category.assoc, he, Category.assoc, Category.assoc, hp])
    (by rw [← Category.assoc, he, Category.assoc, Category.assoc, hq]) hf hg
    (Category.id_comp _).symm (Category.id_comp _).symm hxf hxg
  have := kanComplex_hoPullback vA (x ≫ e₀ ≫ p₀)
  have := kanComplex_hoPullback vB (x ≫ e₀ ≫ q₀)
  have := kanComplex_hoPullback vC (x ≫ e₀ ≫ p₀ ≫ f₀)
  -- over the contractible homotopy fibre of the bases the fibre product is the product
  let c := hoPullback.snd vC (x ≫ e₀ ≫ p₀ ≫ f₀)
  have hc : IsWeakEquivalence c := isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence hC _
  let F := hoPullback.map f₁ i f₀ hf hxf
  let G := hoPullback.map g₁ i g₀ hg hxg
  let M := hoPullback.map (f := F) (g := G) (f' := F ≫ c) (g' := G ≫ c) (𝟙 _) (𝟙 _) c
    (Category.id_comp _).symm (Category.id_comp _).symm
  have hM : IsWeakEquivalence M := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) hc _ _
  let I := hoPullbackIsoTensor SSet.stdSimplex.isTerminalObj₀ (F ≫ c) (G ≫ c)
  have hM₁ : (M ≫ I.hom) ≫ fst _ _ = hoPullback.fst F G := by
    rw [Category.assoc]
    exact (congrArg (M ≫ ·) (lift_fst _ _)).trans
      ((hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _))
  have hM₂ : (M ≫ I.hom) ≫ snd _ _ = hoPullback.snd F G := by
    rw [Category.assoc]
    exact (congrArg (M ≫ ·) (lift_snd _ _)).trans
      ((hoPullback.map_snd _ _ _ _ _).trans (Category.comp_id _))
  let N₁ := hoPullback.map (f := vQ) (g := x ≫ e₀) (f' := vA) (g' := x ≫ e₀ ≫ p₀) p₁ i p₀ hp
    (by simp [i])
  let N₂ := hoPullback.map (f := vQ) (g := x ≫ e₀) (f' := vB) (g' := x ≫ e₀ ≫ q₀) q₁ i q₀ hq
    (by simp [i])
  have hN : IsIso (lift N₁ N₂) := isIso_lift_hoPullback_map _ _ _ _ _ _ _ _ _ _ i₁
    isIso_lift_id_stdSimplex_zero i₀
  have e : hoPullback.map e₁ (𝟙 _) e₀ he hx ≫ lift N₁ N₂ = hoPullback.lift sq.w ≫ M ≫ I.hom := by
    rw [comp_lift]
    refine CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans ?_) ((lift_snd _ _).trans ?_)
    · refine Eq.trans ?_ ((hoPullback.lift_fst sq.w).symm.trans
        ((congrArg (hoPullback.lift sq.w ≫ ·) hM₁.symm).trans (Category.assoc _ _ _).symm))
      exact (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
        (hoPullback.map_congr _ _ rfl (Category.comp_id _) rfl)
    · refine Eq.trans ?_ ((hoPullback.lift_snd sq.w).symm.trans
        ((congrArg (hoPullback.lift sq.w ≫ ·) hM₂.symm).trans (Category.assoc _ _ _).symm))
      exact (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
        (hoPullback.map_congr _ _ rfl (Category.comp_id _) rfl)
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso (lift N₁ N₂)) ?_
  rw [e]
  exact sq.isWeakEquivalence_lift.comp (hM.comp (isWeakEquivalence_of_isIso _))

/-- The same with the components exchanged. -/
theorem injective_mapπ₀_hoPullback_map_lift_swap {E E' : SSet.{u}} [SSet.KanComplex E]
    [SSet.KanComplex E'] {t v : E ⟶ B} {t' v' : E' ⟶ B'} {e : E ⟶ E'} {b : B ⟶ B'}
    (ht : t ≫ b = e ≫ t') (hv : v ≫ b = e ≫ v') {y x : Δ[0] ⟶ B} {y' x' : Δ[0] ⟶ B'}
    (hy : y ≫ b = 𝟙 _ ≫ y') (hx : x ≫ b = 𝟙 _ ≫ x')
    (hr : IsWeakEquivalence (hoPullback.map e (𝟙 _) b hv hx))
    (h : ∀ m : hoVertex (SSet.yonedaEquiv y) ⟶ hoVertex (SSet.yonedaEquiv y),
      (hoMap b).map m = 𝟙 _ → m = 𝟙 _)
    (w : lift v t ≫ (b ⊗ₘ b) = e ≫ lift v' t') (w' : lift x y ≫ (b ⊗ₘ b) = 𝟙 _ ≫ lift x' y') :
    Function.Injective (SSet.mapπ₀ (hoPullback.map e (𝟙 _) (b ⊗ₘ b) w w')) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_tensor B B
  let s := lift (snd B B) (fst B B)
  let s' := lift (snd B' B') (fst B' B')
  have hs : IsIso s := ⟨s, by ext : 1 <;> simp [s], by ext : 1 <;> simp [s]⟩
  have hD := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id E)
    (isWeakEquivalence_id Δ[0]) (isWeakEquivalence_of_isIso s)
    (f := lift v t) (f' := lift t v) (g := lift x y) (g' := lift y x) (by simp [s]) (by simp [s])
  have key := injective_mapπ₀_hoPullback_map_lift ht hv hy hx hr h
    (by rw [lift_map, comp_lift, ht, hv]) (by rw [lift_map, comp_lift, hy, hx])
  have comm : hoPullback.map e (𝟙 _) (b ⊗ₘ b) w w' ≫
      hoPullback.map (f := lift v' t') (f' := lift t' v') (g := lift x' y') (g' := lift y' x')
        (𝟙 _) (𝟙 _) s' (by simp [s']) (by simp [s']) =
      hoPullback.map (f := lift v t) (f' := lift t v) (g := lift x y) (g' := lift y x)
        (𝟙 _) (𝟙 _) s (by simp [s]) (by simp [s]) ≫
      hoPullback.map e (𝟙 _) (b ⊗ₘ b)
        (by rw [lift_map, comp_lift, ht, hv]) (by rw [lift_map, comp_lift, hy, hx]) := by
    rw [hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ (by simp) (by simp) (by ext : 1 <;> simp [s, s'])
  intro c c' hc
  apply hD.bijective_mapπ₀.1
  apply key
  have := congrArg (SSet.mapπ₀ (hoPullback.map (f := lift v' t') (f' := lift t' v')
    (g := lift x' y') (g' := lift y' x') (𝟙 _) (𝟙 _) s' (by simp [s']) (by simp [s']))) hc
  simp only [← SSet.mapπ₀_comp_apply] at this ⊢
  rw [comm] at this
  exact this

section Arrows

variable {P X Z V : SimplicialObject SSet.{u}} {a : P ⟶ X} {b : P ⟶ Z} {f : X ⟶ V} {g : Z ⟶ V}

/-- **Arrows of a homotopy pullback** over an essentially constant base are determined by their
images in the product of the sides, when the loops of the corner at one of the ends are determined
by theirs. -/
theorem injective_mapπ₀_mapSpace_map_lift (kP : ∀ n, SSet.KanComplex (P.obj n))
    (kX : ∀ n, SSet.KanComplex (X.obj n)) (kZ : ∀ n, SSet.KanComplex (Z.obj n))
    (kV : ∀ n, SSet.KanComplex (V.obj n))
    (h : ∀ n, IsHomotopyPullback (a.app n) (b.app n) (f.app n) (g.app n))
    (hV : ∀ i : Fin 2, IsWeakEquivalence (V.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op))
    (x y : (P _⦋0⦌) _⦋0⦌) (hz : HasLoopsOfSides (a.app (op ⦋0⦌)) (b.app (op ⦋0⦌)) x ∨
      HasLoopsOfSides (a.app (op ⦋0⦌)) (b.app (op ⦋0⦌)) y) :
    Function.Injective (SSet.mapπ₀ (mapSpace.map (lift a b) x y)) := by
  let j : P ⟶ X ⊗ Z := lift a b
  have hj₁ : j ≫ fst X Z = a := lift_fst _ _
  have hj₂ : j ≫ snd X Z = b := lift_snd _ _
  have kQ : ∀ n, SSet.KanComplex ((X ⊗ Z).obj n) := fun n =>
    have := kX n
    have := kZ n
    kanComplex_tensor (X.obj n) (Z.obj n)
  have hi : ∀ n, IsIso (lift ((fst X Z).app n) ((snd X Z).app n)) := fun n => by
    change IsIso (lift (fst (X.obj n) (Z.obj n)) (snd (X.obj n) (Z.obj n)))
    rw [lift_fst_snd]
    infer_instance
  have hsq : ∀ n, IsHomotopyPullback (j.app n ≫ (fst X Z).app n) (j.app n ≫ (snd X Z).app n)
      (f.app n) (g.app n) := fun n => by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, hj₁, hj₂]
    exact h n
  have hc : ∀ z : (P _⦋0⦌) _⦋0⦌, (SSet.const z : Δ[0] ⟶ P _⦋0⦌) ≫ j.app (op ⦋0⦌) =
      𝟙 _ ≫ SSet.const ((j.app (op ⦋0⦌)).app _ z) := fun z => by
    rw [SSet.const_comp, Category.id_comp]
  have hr : ∀ (i : Fin 2) (z : (P _⦋0⦌) _⦋0⦌), IsWeakEquivalence (hoPullback.map
      (f := P.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) (g := SSet.const z)
      (f' := (X ⊗ Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
      (g' := SSet.const ((j.app (op ⦋0⦌)).app _ z)) (j.app (op ⦋1⦌)) (𝟙 Δ[0]) (j.app (op ⦋0⦌))
      (j.naturality _) (hc z)) := fun i z => by
    have := kP (op ⦋1⦌)
    have := kP (op ⦋0⦌)
    have := kX (op ⦋1⦌)
    have := kX (op ⦋0⦌)
    have := kZ (op ⦋1⦌)
    have := kZ (op ⦋0⦌)
    have := kV (op ⦋1⦌)
    have := kV (op ⦋0⦌)
    exact isWeakEquivalence_hoPullback_map_of_squares (hsq (op ⦋1⦌)) (hsq (op ⦋0⦌)) (hi _) (hi _)
      _ ((fst X Z).naturality _) ((snd X Z).naturality _) (f.naturality _) (g.naturality _) (hV i) _
  have := kP (op ⦋1⦌)
  have := kP (op ⦋0⦌)
  have := kQ (op ⦋1⦌)
  have := kQ (op ⦋0⦌)
  have hk : ∀ z, HasLoopsOfSides (a.app (op ⦋0⦌)) (b.app (op ⦋0⦌)) z →
      ∀ m : hoVertex (SSet.yonedaEquiv (SSet.const z : Δ[0] ⟶ P _⦋0⦌)) ⟶
        hoVertex (SSet.yonedaEquiv (SSet.const z : Δ[0] ⟶ P _⦋0⦌)),
      (hoMap (j.app (op ⦋0⦌))).map m = 𝟙 _ → m = 𝟙 _ := fun z hz m hm => by
    have hz' : HasLoopsOfSides (a.app (op ⦋0⦌)) (b.app (op ⦋0⦌))
        (SSet.yonedaEquiv (SSet.const z : Δ[0] ⟶ P _⦋0⦌)) := by rwa [SSet.yonedaEquiv_const]
    obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
    refine hz' _ ?_ ?_
    · exact (congrArg (hoMap ((fst X Z).app (op ⦋0⦌))).map hm).trans (hoMap_id _ _)
    · exact (congrArg (hoMap ((snd X Z).app (op ⦋0⦌))).map hm).trans (hoMap_id _ _)
  obtain hz | hz := hz
  · exact injective_mapπ₀_hoPullback_map_lift (t := P.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (v := P.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (j.naturality _) (j.naturality _) (hc x)
      (hc y) (hr 1 y) (hk x hz) _ _
  · exact injective_mapπ₀_hoPullback_map_lift_swap
      (t := P.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
      (v := P.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (j.naturality _) (j.naturality _) (hc y)
      (hc x) (hr 0 x) (hk y hz) _ _

/-- **Arrows of a homotopy pullback** over an essentially constant base with the same ends and the
same images in the sides are equal, when the loops of the corner at one of the ends are determined
by their images. -/
theorem hoArrow_eq_of_sides (kP : ∀ n, SSet.KanComplex (P.obj n))
    (kX : ∀ n, SSet.KanComplex (X.obj n)) (kZ : ∀ n, SSet.KanComplex (Z.obj n))
    (kV : ∀ n, SSet.KanComplex (V.obj n))
    (h : ∀ n, IsHomotopyPullback (a.app n) (b.app n) (f.app n) (g.app n))
    (hV : ∀ i : Fin 2, IsWeakEquivalence (V.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op))
    {γ γ' : HoArrow P} (hs : γ.src = γ'.src) (ht : γ.tgt = γ'.tgt) (ha : γ.map a = γ'.map a)
    (hb : γ.map b = γ'.map b) (hz : HasLoopsOfSides (a.app (op ⦋0⦌)) (b.app (op ⦋0⦌)) γ.src ∨
      HasLoopsOfSides (a.app (op ⦋0⦌)) (b.app (op ⦋0⦌)) γ.tgt) : γ = γ' := by
  have hj : γ.map (lift a b) = γ'.map (lift a b) := by
    refine FurtherTheory.FusionLoops.HigherCat.HoArrow.eq_of_map_fst_snd
      (congrArg (((lift a b).app (op ⦋0⦌)).app (op ⦋0⦌)) hs)
      (congrArg (((lift a b).app (op ⦋0⦌)).app (op ⦋0⦌)) ht) ?_ ?_
    · rw [HoArrow.map_map, HoArrow.map_map, lift_fst]
      exact ha
    · rw [HoArrow.map_map, HoArrow.map_map, lift_snd]
      exact hb
  obtain ⟨x, y, c⟩ := γ
  obtain ⟨x', y', c'⟩ := γ'
  obtain rfl : x = x' := hs
  obtain rfl : y = y' := ht
  exact congrArg (fun c => (⟨x, y, c⟩ : HoArrow P))
    (injective_mapπ₀_mapSpace_map_lift kP kX kZ kV h hV x y hz
      (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hj).2)).2))

end Arrows

end HigherCat
