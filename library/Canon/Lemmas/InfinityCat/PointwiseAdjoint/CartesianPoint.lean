import Canon.Lemmas.InfinityCat.CartesianAdjunction
import Canon.Lemmas.InfinityCat.CoCartesianSectionsFullyFaithful
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Affine
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ArrowsIntoSection
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsClasses

/-!
# The pointwise criterion holds at a Cartesian composite

Let `α` be an arrow of `K` with a point `w` of `Z` over its end, `ε` an arrow over `w` from the
value of `b` to that of `N` and let the triangle `σ` compose the value of `b` along `α` with `ε`.
If its long edge is Cartesian, composition with `ε` of the arrows transported along `α` is a weak
equivalence from the arrows `a ⟶ b` at the start of `α` to the arrows `a ⟶ N` at `w`: both are
arrows out of the coCartesian family of the values of `a` into the triangle, read at the two
ends of a left fibration over `Δ²`, and arrows into a Cartesian edge are their restrictions to
its end.  This is the pointwise description of pushforward along an affine map.

## Main results

* `InfinityCat.sectionArrows.isWeakEquivalence_restrict_end`: arrows into a Cartesian edge.
* `InfinityCat.isWeakEquivalence_comp_section`: transport through a triangle of spaces.
* `InfinityCat.isWeakEquivalence_pairsPush_of_isCartesianEdge`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

/-- If `R₀ ≫ e₀ = R₁ ≫ e₁`, the maps `R₀`, `e₁`, `R₁ ≫ e₂` are weak equivalences and `s` is a
section of `e₁`, then `e₀ ≫ s ≫ e₂` is a weak equivalence. -/
theorem isWeakEquivalence_comp_section {X A B C D : SSet.{u}} {R₀ : X ⟶ A} {e₀ : A ⟶ B}
    {R₁ : X ⟶ C} {e₁ : C ⟶ B} {e₂ : C ⟶ D} {s : B ⟶ C} (hR₀ : HigherCat.IsWeakEquivalence R₀)
    (h : R₀ ≫ e₀ = R₁ ≫ e₁) (he₁ : HigherCat.IsWeakEquivalence e₁) (hs : s ≫ e₁ = 𝟙 B)
    (h₂ : HigherCat.IsWeakEquivalence (R₁ ≫ e₂)) :
    HigherCat.IsWeakEquivalence (e₀ ≫ s ≫ e₂) := by
  refine hR₀.of_comp_left fun W _ => ?_
  have hs' : Function.LeftInverse (HigherCat.HomotopyClass.precomp s W)
      (HigherCat.HomotopyClass.precomp e₁ W) := fun x => by
    have := congrArg (fun f => HigherCat.HomotopyClass.precomp f W x) hs
    rwa [HigherCat.HomotopyClass.precomp_comp, HigherCat.HomotopyClass.precomp_id] at this
  have hs'' : Function.RightInverse (HigherCat.HomotopyClass.precomp s W)
      (HigherCat.HomotopyClass.precomp e₁ W) := fun y => by
    obtain ⟨x, rfl⟩ := (he₁ W).2 y
    rw [hs' x]
  refine (congrArg Function.Bijective ?_).mpr (h₂ W)
  funext y
  rw [reassoc_of% h, HigherCat.HomotopyClass.precomp_comp, HigherCat.HomotopyClass.precomp_comp,
    HigherCat.HomotopyClass.precomp_comp, HigherCat.HomotopyClass.precomp_comp]
  exact congrArg _ (hs'' _)

namespace sectionArrows

variable {E S K L L' X : SSet.{u}} {q : E ⟶ S} {a b : K ⟶ E}

/-- A family of arrows over a map `j : L ⟶ K`, as a map into the space of them. -/
theorem exists_curry (j : L ⟶ K) (H : Δ[1] ⊗ (L ⊗ X) ⟶ E)
    (h₀ : endIncl 0 _ ≫ H = fst L X ≫ j ≫ a) (h₁ : endIncl 1 _ ≫ H = fst L X ≫ j ≫ b)
    (hq : H ≫ q = snd _ _ ≫ fst L X ≫ j ≫ a ≫ q) :
    ∃ I : X ⟶ mapOver j (proj q a b),
      arrow ((L ◁ I) ≫ mapOver.ev j (proj q a b)) = H := by
  obtain ⟨m, hm, hmH⟩ := exists_lift (q := q) (a := a) (b := b) (fst L X ≫ j)
    H (by rw [h₀, Category.assoc]) (by rw [h₁, Category.assoc]) (by rw [hq, Category.assoc])
  exact ⟨mapOver.curry j _ m hm, by rw [mapOver.whiskerLeft_curry_ev, hmH]⟩

/-- The cylinder of the evaluation starts at the values of `a`. -/
theorem endIncl_zero_arrow_ev (j : L ⟶ K) :
    endIncl 0 _ ≫ arrow (mapOver.ev j (proj q a b)) = fst L _ ≫ j ≫ a := by
  rw [endIncl_zero_arrow, reassoc_of% mapOver.ev_comp]

/-- The cylinder of the evaluation ends at the values of `b`. -/
theorem endIncl_one_arrow_ev (j : L ⟶ K) :
    endIncl 1 _ ≫ arrow (mapOver.ev j (proj q a b)) = fst L _ ≫ j ≫ b := by
  rw [endIncl_one_arrow, reassoc_of% mapOver.ev_comp]

/-- The cylinder of the evaluation is vertical. -/
theorem arrow_ev_comp_proj (j : L ⟶ K) :
    arrow (mapOver.ev j (proj q a b)) ≫ q = snd _ _ ≫ fst L _ ≫ j ≫ a ≫ q := by
  rw [arrow_comp_proj, reassoc_of% mapOver.ev_comp]

/-- Arrows into values along a map are the arrows into the values of composites. -/
theorem exists_transfer {K' : SSet.{u}} {a' b' : K' ⟶ E} (j : L ⟶ K) (j' : L ⟶ K')
    (ha : j ≫ a = j' ≫ a') (hb : j ≫ b = j' ≫ b') :
    ∃ I : mapOver j (proj q a b) ⟶ mapOver j' (proj q a' b'), IsIso I ∧
      arrow ((L ◁ I) ≫ mapOver.ev j' (proj q a' b')) = arrow (mapOver.ev j (proj q a b)) := by
  obtain ⟨I, hI⟩ := exists_curry (q := q) (a := a') (b := b') j'
    (arrow (mapOver.ev j (proj q a b))) (by rw [endIncl_zero_arrow_ev, ha])
    (by rw [endIncl_one_arrow_ev, hb]) (by rw [arrow_ev_comp_proj, reassoc_of% ha])
  obtain ⟨J, hJ⟩ := exists_curry (q := q) (a := a) (b := b) j
    (arrow (mapOver.ev j' (proj q a' b'))) (by rw [endIncl_zero_arrow_ev, ha])
    (by rw [endIncl_one_arrow_ev, hb]) (by rw [arrow_ev_comp_proj, reassoc_of% ha])
  refine ⟨I, ⟨J, mapOver_hom_ext ?_, mapOver_hom_ext ?_⟩, hI⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, arrow_comp, hJ, ← arrow_comp, hI,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, arrow_comp, hI, ← arrow_comp, hJ,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **Arrows into a Cartesian edge** are determined by their ends up to a contractible choice. -/
theorem isWeakEquivalence_restrict_end [InnerFibration q] {a b : Δ[1] ⟶ E} (hab : a ≫ q = b ≫ q)
    (hb : SSet.IsCartesianEdge q (SSet.yonedaEquiv b)) :
    HigherCat.IsWeakEquivalence (mapOver.precomp
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) (Category.comp_id _)
      (proj q a b)) := by
  refine CobordismLow.isWeakEquivalence_of_rlp fun {A B} i _ => ⟨fun {top bot} sq => ?_⟩
  let A' : B.Subcomplex := Subcomplex.range i
  have hi : Subcomplex.toRange i ≫ A'.ι = i := rfl
  have : IsIso (Subcomplex.toRange i) := inferInstance
  let f := mapOver.ev (𝟙 Δ[1]) (proj q a b)
  let w : B ⟶ sectionArrows q a b :=
    lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B) ≫ (Δ[0] ◁ bot) ≫ mapOver.ev _ (proj q a b)
  obtain ⟨l, hlA, hlw, hl⟩ := exists_lift_of_target (q := q) (a := a) (b := b) hab A'
    ((Δ[1] : SSet.{u}) ◁ inv (Subcomplex.toRange i) ≫ (Δ[1] ◁ top) ≫ f) w (fst _ _)
    (fun k => by
      rw [cylinderEdge, lift_fst, ← SSet.yonedaEquiv_comp, Category.id_comp]
      exact hb)
    (by simp only [f, Category.assoc, mapOver.ev_comp, Category.comp_id, whiskerLeft_fst])
    (by simp [w, mapOver.ev_comp, SSet.comp_const])
    (by
      rw [← cancel_epi (Subcomplex.toRange i)]
      have h := congrArg (fun k => lift (stdSimplex.isTerminalObj₀.from A) (𝟙 A) ≫
        (Δ[0] ◁ k) ≫ mapOver.ev _ (proj q a b)) sq.w
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        mapOver.whiskerLeft_precomp_ev, lift_whiskerLeft_assoc, Category.id_comp,
        whisker_exchange_assoc, lift_whiskerRight_assoc, SSet.comp_const] at h
      rw [reassoc_of% hi, endIncl, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc,
        comp_lift, IsIso.hom_inv_id, SSet.comp_const, lift_whiskerLeft_assoc, Category.id_comp,
        h]
      simp only [w, comp_lift_assoc, lift_whiskerLeft_assoc, Category.id_comp]
      congr 1)
  refine ⟨⟨⟨mapOver.curry (𝟙 Δ[1]) (proj q a b) l (by rw [hl, Category.comp_id]), ?_, ?_⟩⟩⟩
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev, ← hi,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, hlA,
      ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev]
    have : IsIso (lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B)) :=
      ⟨snd _ _, lift_snd _ _, CartesianMonoidalCategory.hom_ext _ _
        (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)⟩
    refine (cancel_epi (lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B))).1 ?_
    rw [lift_whiskerRight_assoc, SSet.comp_const]
    exact hlw

/-- Restricting families of arrows along a map of parameters restricts their cylinders. -/
theorem arrow_precomp {X : SSet.{u}} (i : L' ⟶ L) {j : L ⟶ K} {j' : L' ⟶ K} (hi : i ≫ j = j')
    (I : X ⟶ mapOver j (proj q a b)) :
    arrow ((L' ◁ (I ≫ mapOver.precomp i hi _)) ≫ mapOver.ev j' (proj q a b)) =
      (Δ[1] : SSet.{u}) ◁ (i ▷ X) ≫ arrow ((L ◁ I) ≫ mapOver.ev j (proj q a b)) := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, arrow_comp]

/-- **Arrows into values along a Cartesian edge** are determined by their ends up to a
contractible choice. -/
theorem isWeakEquivalence_precomp_end [InnerFibration q] (hab : a ≫ q = b ≫ q)
    (k : (Δ[1] : SSet.{u}) ⟶ K) (hk : SSet.IsCartesianEdge q (SSet.yonedaEquiv (k ≫ b)))
    {v : Δ[0] ⟶ K} (hv : SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ k = v) :
    HigherCat.IsWeakEquivalence (mapOver.precomp
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) hv (proj q a b)) := by
  obtain ⟨I, hI, hIe⟩ := exists_transfer (q := q) (a := a) (b := b) (a' := k ≫ a) (b' := k ≫ b)
    k (𝟙 _) (Category.id_comp _).symm (Category.id_comp _).symm
  obtain ⟨J, hJ, hJe⟩ := exists_transfer (q := q) (a := a) (b := b) (a' := k ≫ a) (b' := k ≫ b)
    v (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) (by rw [← hv, Category.assoc])
    (by rw [← hv, Category.assoc])
  refine (HigherCat.isWeakEquivalence_of_isIso J).of_comp_right ?_
  have e : mapOver.precomp (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) hv
      (proj q a b) ≫ J = I ≫ mapOver.precomp _ (Category.comp_id _) _ := by
    refine mapOver_hom_ext ?_
    rw [arrow_precomp, hIe, MonoidalCategory.whiskerLeft_comp, Category.assoc, arrow_comp, hJe,
      ← arrow_comp, mapOver.whiskerLeft_precomp_ev, arrow_comp]
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso I).comp
    (isWeakEquivalence_restrict_end (by rw [Category.assoc, Category.assoc, hab]) hk)

end sectionArrows

/-- The square that runs along the first side of a triangle at the start and along the long side
at the end: `(v, t) ↦ v + v ∧ t`. -/
def compositeSquare : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] :=
  lift (fst _ _) SSet.InitialVertex.minMap ≫ squareOntoTriangle

/-- The diagonal of the square of a triangle is its long side. -/
theorem squareOntoTriangle_diag {Y : SSet.{u}} (g : Y ⟶ Δ[1]) :
    lift g g ≫ squareOntoTriangle = g ≫ stdSimplex.δ 1 := by
  apply NatTrans.ext
  funext ⟨⟨m⟩⟩
  refine ConcreteCategory.hom_ext _ _ fun y => ?_
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  exact (by decide : ∀ r : Fin 2,
    (if r = 1 then (2 : Fin 3) else r.castSucc) = (1 : Fin 3).succAbove r) (g.app _ y l)

/-- The square starts along the first side. -/
theorem lift_zero_compositeSquare {Y : SSet.{u}} (g : Y ⟶ Δ[1]) :
    lift g (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ compositeSquare = g ≫ stdSimplex.δ 2 := by
  rw [compositeSquare, comp_lift_assoc, lift_fst, SSet.lift_comp_minMap_const_zero,
    squareOntoTriangle_ι₀]

/-- The square ends along the long side. -/
theorem lift_one_compositeSquare {Y : SSet.{u}} (g : Y ⟶ Δ[1]) :
    lift g (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ compositeSquare = g ≫ stdSimplex.δ 1 := by
  rw [compositeSquare, comp_lift_assoc, lift_fst, SSet.lift_comp_minMap_const_one,
    squareOntoTriangle_diag]

/-- The side of the square at the sources is the first vertex. -/
theorem zero_lift_compositeSquare {Y : SSet.{u}} (g : Y ⟶ Δ[1]) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) g ≫ compositeSquare =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ stdSimplex.δ 2 := by
  rw [compositeSquare, comp_lift_assoc, lift_fst, SSet.lift_const_zero_comp_minMap,
    squareOntoTriangle_ι₀]

/-- The side of the square at the targets is the last side. -/
theorem one_lift_compositeSquare {Y : SSet.{u}} (g : Y ⟶ Δ[1]) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) g ≫ compositeSquare = g ≫ stdSimplex.δ 0 := by
  rw [compositeSquare, comp_lift_assoc, lift_fst, SSet.lift_const_one_comp_minMap,
    ι₁_squareOntoTriangle]

variable {E S K Z : SSet.{u}} {q : E ⟶ S} {a b : K ⟶ E} {a' N : Z ⟶ E} {z : Z ⟶ K}

/-- **Composition with a map out of pairs as transport over the last side of a triangle**: a
family of pairs at a point `w` gives arrows over the last side of `σ` that start at the arrows of
the pairs and end at their composites. -/
theorem exists_transport_of_pairs {ε : Z ⊗ Δ[1] ⟶ E}
    {c : pullback (sectionArrows.proj q a b) z ⟶ sectionArrows q a' N}
    {P : pullback (sectionArrows.proj q a b) z ⊗ Δ[2] ⟶ E}
    (hPq : P ≫ q = fst _ _ ≫ pullback.snd _ z ≫ z ≫ a ≫ q)
    (hP₂ : (_ ◁ stdSimplex.δ 2) ≫ P =
      (β_ _ Δ[1]).hom ≫ sectionArrows.arrow (pullback.fst (sectionArrows.proj q a b) z))
    (hP₀ : (_ ◁ stdSimplex.δ 0) ≫ P = pullback.snd _ z ▷ Δ[1] ≫ ε)
    (hP₁ : (_ ◁ stdSimplex.δ 1) ≫ P = (β_ _ Δ[1]).hom ≫ sectionArrows.arrow c)
    {L : SSet.{u}} (κ : L ⟶ pullback (sectionArrows.proj q a b) z) {w : Δ[0] ⟶ Z}
    (hκ : κ ≫ pullback.snd _ z = stdSimplex.isTerminalObj₀.from _ ≫ w) {a₂ σ : Δ[2] ⟶ E}
    (ha₂ : stdSimplex.δ 0 ≫ a₂ = stdSimplex.isTerminalObj₀.from _ ≫ w ≫ z ≫ a)
    (hσ₀ : stdSimplex.δ 0 ≫ σ =
      lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ w ▷ Δ[1] ≫ ε) :
    ∃ s : L ⟶ mapOver (stdSimplex.δ 0) (sectionArrows.proj q a₂ σ),
      (Δ[1] : SSet.{u}) ◁ endIncl 0 L ≫
          sectionArrows.arrow ((Δ[1] ◁ s) ≫ mapOver.ev _ (sectionArrows.proj q a₂ σ)) =
        sectionArrows.arrow (κ ≫ pullback.fst _ z) ∧
      (Δ[1] : SSet.{u}) ◁ endIncl 1 L ≫
          sectionArrows.arrow ((Δ[1] ◁ s) ≫ mapOver.ev _ (sectionArrows.proj q a₂ σ)) =
        sectionArrows.arrow (κ ≫ c) := by
  let sq : Δ[1] ⊗ (Δ[1] ⊗ L) ⟶ L ⊗ Δ[2] :=
    lift (snd _ _ ≫ snd _ _) (Δ[1] ◁ fst _ _ ≫ compositeSquare)
  have hP0 : ∀ {Y : SSet.{u}} (x : Y ⟶ pullback (sectionArrows.proj q a b) z),
      lift x ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : Y ⟶ Δ[1]) ≫
        (stdSimplex.δ 2 : (Δ[1] : SSet.{u}) ⟶ Δ[2])) ≫ P =
        x ≫ pullback.snd _ z ≫ z ≫ a := fun {Y} x => by
    have e : lift x ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : Y ⟶ Δ[1]) ≫
        (stdSimplex.δ 2 : (Δ[1] : SSet.{u}) ⟶ Δ[2])) =
        lift x (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ _ ◁ stdSimplex.δ 2 :=
      (lift_whiskerLeft _ _ _).symm
    rw [e, Category.assoc, hP₂, lift_braiding_hom_assoc,
      show lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) x = x ≫ endIncl 0 _ from by
        rw [comp_lift, SSet.comp_const, Category.comp_id],
      Category.assoc, sectionArrows.endIncl_zero_arrow, pullback.condition_assoc]
  obtain ⟨s, hs⟩ := sectionArrows.exists_curry (q := q) (a := a₂) (b := σ) (X := L)
    (stdSimplex.δ 0) (sq ≫ κ ▷ Δ[2] ≫ P)
    (by
      simp only [sq, endIncl, comp_lift_assoc, lift_whiskerRight_assoc, lift_snd_assoc,
        lift_whiskerLeft_assoc, Category.id_comp, Category.assoc]
      rw [zero_lift_compositeSquare, hP0, ha₂, Category.assoc, reassoc_of% hκ, ← Category.assoc,
        ← Category.assoc (fst _ _)]
      congr 1)
    (by
      simp only [sq, endIncl, comp_lift_assoc, lift_whiskerRight_assoc, lift_snd_assoc,
        lift_whiskerLeft_assoc, Category.id_comp, Category.assoc]
      rw [one_lift_compositeSquare, ← lift_whiskerLeft_assoc, hP₀, lift_whiskerRight_assoc,
        Category.assoc, hκ, hσ₀, comp_lift_assoc, lift_whiskerRight_assoc, Category.comp_id]
      congr 2)
    (by
      simp only [sq, Category.assoc, hPq, lift_whiskerRight_assoc, lift_fst_assoc]
      rw [reassoc_of% hκ, reassoc_of% ha₂]
      simp only [← Category.assoc]
      congr 4)
  refine ⟨s, ?_, ?_⟩
  · rw [hs, sectionArrows.arrow_comp]
    simp only [sq, endIncl, comp_lift_assoc, lift_whiskerRight_assoc, whiskerLeft_snd_assoc,
      Category.assoc]
    rw [← whiskerLeft_comp_assoc, lift_fst]
    have e : (Δ[1] : SSet.{u}) ◁ (SSet.const (stdSimplex.obj₀Equiv.symm 0) : L ⟶ Δ[1]) =
        lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      ext : 1 <;> simp [SSet.comp_const]
    rw [e, lift_zero_compositeSquare, Category.comp_id, ← lift_whiskerLeft_assoc, hP₂,
      lift_braiding_hom_assoc]
    congr 1
  · rw [hs, sectionArrows.arrow_comp]
    simp only [sq, endIncl, comp_lift_assoc, lift_whiskerRight_assoc, whiskerLeft_snd_assoc,
      Category.assoc]
    rw [← whiskerLeft_comp_assoc, lift_fst]
    have e : (Δ[1] : SSet.{u}) ◁ (SSet.const (stdSimplex.obj₀Equiv.symm 1) : L ⟶ Δ[1]) =
        lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      ext : 1 <;> simp [SSet.comp_const]
    rw [e, lift_one_compositeSquare, Category.comp_id, ← lift_whiskerLeft_assoc, hP₁,
      lift_braiding_hom_assoc]
    congr 1

open mappingFibration in
/-- The evaluation of composition with a map out of pairs. -/
theorem pairsPush_ev {M W : SSet.{u}} {m : M ⟶ K} {p : W ⟶ Z} (c₀ : pullback m z ⟶ W)
    (hc₀ : c₀ ≫ p = pullback.snd m z) (T : Over K) :
    (pullback T.hom z ◁ pairsPush c₀ hc₀ T) ≫ mapOver.ev (pullback.snd T.hom z) p =
      cylinderPair T.hom z _ ≫ pairsMap (mapOver.ev T.hom m) (mapOver.ev_comp _ _) z ≫ c₀ := by
  have hΦ : (cylinderPair T.hom z (mapOver T.hom m) ≫
      pairsMap (mapOver.ev T.hom m) (mapOver.ev_comp _ _) z ≫ c₀) ≫ p =
      fst _ _ ≫ pullback.snd T.hom z := by
    rw [Category.assoc, Category.assoc, hc₀, pairsMap, pullback.lift_snd, cylinderPair,
      pullback.lift_snd]
  rw [show pairsPush c₀ hc₀ T = mapOver.curry (pullback.snd T.hom z) p _ hΦ from ?_,
    mapOver.whiskerLeft_curry_ev]
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext ?_
  change cylinderPair T.hom z _ ≫ pairsMap h.1 h.2 z ≫ c₀ =
    (pullback T.hom z ◁ SSet.yonedaEquiv.symm h) ≫ cylinderPair T.hom z _ ≫ _
  rw [← reassoc_of% cylinderPair_natural T.hom z]
  refine congrArg (_ ≫ ·) (((congrArg (· ≫ c₀) ?_)).trans (Category.assoc _ _ _))
  rw [pairsMap_comp]
  congr 1
  exact (mapOver.whiskerLeft_yonedaEquiv_symm_ev T.hom m h).symm

open mappingFibration in
/-- Composition with a map out of pairs followed by restriction to a family of pairs, evaluated. -/
theorem pairsPush_precomp_ev {M W T A : SSet.{u}} {m : M ⟶ K} {p : W ⟶ Z}
    (c₀ : pullback m z ⟶ W) (hc₀ : c₀ ≫ p = pullback.snd m z) {α : T ⟶ K}
    (e : A ⟶ pullback α z) {x : A ⟶ Z} (hx : e ≫ pullback.snd α z = x) :
    (A ◁ (pairsPush c₀ hc₀ (Over.mk α) ≫ mapOver.precomp e hx p)) ≫ mapOver.ev x p =
      pullback.lift ((e ≫ pullback.fst α z) ▷ _ ≫ mapOver.ev α m) (fst _ _ ≫ x)
        (by rw [Category.assoc, mapOver.ev_comp, whiskerRight_fst_assoc, Category.assoc,
          pullback.condition, reassoc_of% hx, Category.assoc]) ≫ c₀ := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev]
  refine ((whisker_exchange_assoc e _ _).trans
    (congrArg (e ▷ _ ≫ ·) (pairsPush_ev c₀ hc₀ (Over.mk α)))).trans ?_
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ c₀) (pullback.hom_ext ?_ ?_)
  · simp only [pairsMap, cylinderPair, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    simp only [← Category.assoc]
    refine congrArg (· ≫ mapOver.ev α m) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  · simp only [pairsMap, cylinderPair, Category.assoc, pullback.lift_snd]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd α z)
      (whiskerRight_fst _ _))).trans ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) hx))

open sectionArrows mappingFibration in
/-- **The pointwise criterion at a Cartesian composite.**  If the triangle `σ` over `α` composes
the value of `b` along `α` with `ε` at `w` and its long edge is Cartesian, composition with a
map out of pairs that composes with `ε` is a weak equivalence from maps out of `α`, read at its
end and `w`. -/
theorem isWeakEquivalence_pairsPush_of_isCartesianEdge [InnerFibration q]
    (ha : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (a.app _ e)) (ha' : z ≫ a = a') {ε : Z ⊗ Δ[1] ⟶ E}
    (hε₁ : ι₁ ≫ ε = N) (c : pullback (proj q a b) z ⟶ sectionArrows q a' N)
    (hc : c ≫ proj q a' N = pullback.snd _ z) {P : pullback (proj q a b) z ⊗ Δ[2] ⟶ E}
    (hPq : P ≫ q = fst _ _ ≫ pullback.snd _ z ≫ z ≫ a ≫ q)
    (hP₂ : (_ ◁ stdSimplex.δ 2) ≫ P = (β_ _ Δ[1]).hom ≫ arrow (pullback.fst (proj q a b) z))
    (hP₀ : (_ ◁ stdSimplex.δ 0) ≫ P = pullback.snd _ z ▷ Δ[1] ≫ ε)
    (hP₁ : (_ ◁ stdSimplex.δ 1) ≫ P = (β_ _ Δ[1]).hom ≫ arrow c)
    (α : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ K) (w : Δ[0] ⟶ Z) (hw : ι₁ ≫ α = w ≫ z)
    (σ : Δ[2] ⟶ E)
    (hσ₂ : stdSimplex.δ 2 ≫ σ = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ α ≫ b)
    (hσ₀ : stdSimplex.δ 0 ≫ σ = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ w ▷ Δ[1] ≫ ε)
    (hσq : σ ≫ q = lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.σ 1) ≫ α ≫ a ≫ q)
    (hσ : SSet.IsCartesianEdge q (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ σ))) :
    HigherCat.IsWeakEquivalence (pairsPush c hc (Over.mk α) ≫
      mapOver.precomp (pullback.lift ι₁ w hw) (pullback.lift_snd _ _ _) (proj q a' N)) := by
  -- the left fibration over the triangle
  let k₂ : (Δ[2] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] :=
    lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.σ 1)
  let a₂ : Δ[2] ⟶ E := k₂ ≫ α ≫ a
  let m₂ := proj q a₂ σ
  have hab₂ : a₂ ≫ q = σ ≫ q := by simp only [a₂, k₂, Category.assoc, hσq]
  have hm₂ : SSet.leftFibrations m₂ := leftFibrations_proj_of_source hab₂ fun e => by
    simp only [a₂, NatTrans.comp_app_apply]
    exact ha _
  let j : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] := snd _ _ ≫ stdSimplex.δ 2
  let o : ∀ i : Fin 2, (Δ[0] : SSet.{u}) ⟶ Δ[1] := fun i =>
    SSet.const (stdSimplex.obj₀Equiv.symm i)
  let v : ∀ i : Fin 3, (Δ[0] : SSet.{u}) ⟶ Δ[2] := fun i =>
    SSet.const (stdSimplex.obj₀Equiv.symm i)
  have hδ : ∀ (i : Fin 3) (r : Fin 2) (m : Fin 3), i.succAbove r = m →
      o r ≫ (stdSimplex.δ i : (Δ[1] : SSet.{u}) ⟶ Δ[2]) = v m := fun i r m h => by
    simp only [o, v]
    rw [const_comp]
    refine congrArg SSet.const (SSet.stdSimplex.ext _ _ fun l => ?_)
    exact h
  have hιj : ι₁ ≫ j = v 1 := by
    rw [← Category.assoc, ι₁_snd]
    exact hδ 2 1 1 rfl
  have hι₀j : ι₀ ≫ j = v 0 := by
    rw [← Category.assoc, ι₀_snd]
    exact hδ 2 0 0 rfl
  have e₀ : snd Δ[0] Δ[1] ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  have hje : j ≫ a₂ = α ≫ a := by
    have : j ≫ k₂ = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
        simp only [j, k₂, Category.assoc, lift_snd, edge_δ_two_σ_one, Category.comp_id,
          Category.id_comp])
    simp only [a₂, reassoc_of% this]
  have hjb : j ≫ σ = α ≫ b := by
    simp only [j, Category.assoc, hσ₂]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ α ≫ b) e₀).trans (Category.id_comp _))
  have ha₂ : stdSimplex.δ 0 ≫ a₂ = stdSimplex.isTerminalObj₀.from _ ≫ w ≫ z ≫ a := by
    rw [← reassoc_of% hw]
    simp only [a₂, k₂, ← Category.assoc]
    refine congrArg (fun x => (x ≫ α) ≫ a) (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    simp only [Category.assoc, lift_snd, edge_δ_zero_σ_one, ι₁_snd, comp_const]
  have hkv : v 2 ≫ a₂ = w ≫ a' := by
    rw [← hδ 0 1 2 rfl, Category.assoc, ha₂, ← ha', ← Category.assoc (o 1),
      stdSimplex.isTerminalObj₀.hom_ext (o 1 ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      Category.id_comp]
  have hσv : v 2 ≫ σ = w ≫ N := by
    rw [← hδ 0 1 2 rfl, Category.assoc, hσ₀, ← hε₁, ← ι₁_comp_assoc]
    simp only [← Category.assoc]
    refine congrArg (fun x => (x ≫ w ▷ Δ[1]) ≫ ε) (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    simp only [Category.assoc, lift_snd, Category.comp_id, ι₁_snd]
    rfl
  obtain ⟨I, hI, hIe⟩ := exists_transfer (q := q) (a := a) (b := b) (a' := a₂) (b' := σ) α j
    hje.symm hjb.symm
  obtain ⟨J, hJ, hJe⟩ := exists_transfer (q := q) (a := a₂) (b := σ) (a' := a') (b' := N) (v 2) w
    hkv hσv
  have hv₁a : v 1 ≫ a₂ = w ≫ z ≫ a := by rw [← hιj, Category.assoc, hje, reassoc_of% hw]
  have hv₁b : v 1 ≫ σ = w ≫ z ≫ b := by rw [← hιj, Category.assoc, hjb, reassoc_of% hw]
  -- the arrows at the vertex `1`, as pairs at `w`
  let t : mapOver (v 1) m₂ ⟶ Δ[0] ⊗ mapOver (v 1) m₂ :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have ht : ∀ i, endIncl i (Δ[0] ⊗ mapOver (v 1) m₂) ≫ arrow (mapOver.ev (v 1) m₂) =
      fst _ _ ≫ v 1 ≫ ![a₂, σ] i := Fin.forall_fin_two.2
    ⟨endIncl_zero_arrow_ev (q := q) (a := a₂) (b := σ) (v 1),
      endIncl_one_arrow_ev (q := q) (a := a₂) (b := σ) (v 1)⟩
  obtain ⟨f, hf, hfe⟩ := sectionArrows.exists_lift (q := q) (a := a) (b := b)
    (stdSimplex.isTerminalObj₀.from (mapOver (v 1) m₂) ≫ w ≫ z)
    ((Δ[1] : SSet.{u}) ◁ t ≫ arrow (mapOver.ev (v 1) m₂))
    (by rw [← endIncl_naturality_assoc, ht, lift_fst_assoc, Matrix.cons_val_zero, hv₁a,
      Category.assoc, Category.assoc])
    (by rw [← endIncl_naturality_assoc, ht, lift_fst_assoc, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hv₁b, Category.assoc, Category.assoc])
    (by
      rw [Category.assoc]
      refine (congrArg (_ ≫ ·) (arrow_ev_comp_proj (q := q) (a := a₂) (b := σ) (v 1))).trans ?_
      rw [whiskerLeft_snd_assoc, lift_fst_assoc, reassoc_of% hv₁a]
      simp only [Category.assoc])
  obtain ⟨s, hs₀, hs₁⟩ := exists_transport_of_pairs hPq hP₂ hP₀ hP₁
    (pullback.lift f (stdSimplex.isTerminalObj₀.from _ ≫ w) (by rw [hf, Category.assoc]))
    (pullback.lift_snd _ _ _) ha₂ hσ₀
  have hoR : ∀ {Y : SSet.{u}} (i : Fin 2), o i ▷ Y = snd Δ[0] Y ≫ endIncl i Y := fun {Y} i => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [o, SSet.comp_const]
  have et : snd Δ[0] (mapOver (v 1) m₂) ≫ t = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [t])
  have key : pairsPush c hc (Over.mk α) ≫
      mapOver.precomp (pullback.lift ι₁ w hw) (pullback.lift_snd _ _ _) (proj q a' N) =
      I ≫ (mapOver.precomp ι₁ hιj m₂ ≫ s ≫ mapOver.precomp (o 1) (hδ 0 1 2 rfl) m₂) ≫ J := by
    have hs₁' : arrow ((Δ[0] ◁ (s ≫ mapOver.precomp (o 1) (hδ 0 1 2 rfl) m₂)) ≫
        mapOver.ev (v 2) m₂) =
        (Δ[1] : SSet.{u}) ◁ snd Δ[0] _ ≫ arrow (pullback.lift f
          (stdSimplex.isTerminalObj₀.from (mapOver (v 1) m₂) ≫ w)
          (by rw [hf, Category.assoc]) ≫ c) := by
      rw [arrow_precomp, hoR, MonoidalCategory.whiskerLeft_comp, Category.assoc, hs₁]
    refine mapOver_hom_ext ?_
    let Y := I ≫ mapOver.precomp ι₁ hιj m₂
    refine Eq.trans ?_ (Eq.symm
      (show _ = (Δ[1] : SSet.{u}) ◁ (Δ[0] ◁ Y) ≫ (Δ[1] : SSet.{u}) ◁ snd Δ[0] _ ≫
        arrow (pullback.lift f (stdSimplex.isTerminalObj₀.from (mapOver (v 1) m₂) ≫ w)
          (by rw [hf, Category.assoc]) ≫ c) from by
      rw [← hs₁', ← arrow_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
        show I ≫ (mapOver.precomp ι₁ hιj m₂ ≫ s ≫ mapOver.precomp (o 1) (hδ 0 1 2 rfl) m₂) ≫ J =
          (Y ≫ s ≫ mapOver.precomp (o 1) (hδ 0 1 2 rfl) m₂) ≫ J from by
            simp only [Y, Category.assoc]]
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, arrow_comp, hJe, ← arrow_comp]))
    rw [← arrow_comp, ← arrow_comp, pairsPush_precomp_ev]
    conv_rhs => rw [← Category.assoc, ← Category.assoc]
    refine congrArg (fun k => arrow (k ≫ c)) (pullback.hom_ext ?_ ?_)
    · simp only [Category.assoc, pullback.lift_fst]
      refine sectionArrows.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, Category.assoc, hf, mapOver.ev_comp,
          whiskerRight_fst_assoc, hw]
        simp only [← Category.assoc]
        congr 2
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [arrow_comp, arrow_comp, arrow_comp, hfe, ← MonoidalCategory.whiskerLeft_comp_assoc _ _ t,
          et, MonoidalCategory.whiskerLeft_id, Category.id_comp, ← arrow_comp, ← arrow_comp,
          arrow_precomp, hIe, ← arrow_comp]
    · simp only [Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ w) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [key]
  refine (HigherCat.isWeakEquivalence_of_isIso I).comp
    (HigherCat.IsWeakEquivalence.comp ?_ (HigherCat.isWeakEquivalence_of_isIso J))
  have hv₀ : ∀ {L : SSet.{u}} (i : Δ[0] ⟶ L) (k : L ⟶ Δ[2]) (hik : i ≫ k = v 0),
      SSet.leftAnodyne i → HigherCat.IsWeakEquivalence
        (mapOver.precomp k (Category.comp_id k) m₂) := fun {L} i k hik hi => by
    have : Mono i := stdSimplex.isTerminalObj₀.mono_from i
    have : Mono (v 0) := stdSimplex.isTerminalObj₀.mono_from _
    refine (hm₂.isWeakEquivalence_precomp i hi hik).of_comp_right ?_
    have e := mapOver.precomp_comp i k hik (Category.comp_id k) m₂
    rw [e]
    simpa only [hik] using
      hm₂.isWeakEquivalence_precomp (v 0) (leftAnodyne_vertexZero 2) (Category.comp_id (v 0))
  refine isWeakEquivalence_comp_section (R₁ := mapOver.precomp (stdSimplex.δ 0)
    (Category.comp_id _) m₂) (e₁ := mapOver.precomp (o 0) (hδ 0 0 1 rfl) m₂)
    (hv₀ ι₀ j hι₀j leftAnodyne_ι₀_point) ?_ ?_ ?_ ?_
  · rw [mapOver.precomp_comp, mapOver.precomp_comp]
    congr 1
  · have : Mono (o 0) := stdSimplex.isTerminalObj₀.mono_from _
    exact hm₂.isWeakEquivalence_precomp (o 0) (leftAnodyne_vertexZero 1) _
  · refine mapOver_hom_ext ?_
    rw [arrow_precomp, hoR, MonoidalCategory.whiskerLeft_comp, Category.assoc, hs₀,
      pullback.lift_fst, hfe, ← MonoidalCategory.whiskerLeft_comp_assoc, et,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  · have e : mapOver.precomp (stdSimplex.δ 0) (Category.comp_id _) m₂ ≫
        mapOver.precomp (o 1) (hδ 0 1 2 rfl) m₂ =
        mapOver.precomp (stdSimplex.δ 1) (Category.comp_id _) m₂ ≫
          mapOver.precomp (o 1) (hδ 1 1 2 rfl) m₂ := by
      rw [mapOver.precomp_comp, mapOver.precomp_comp]
      congr 1
    rw [e]
    exact (hv₀ (o 0) _ (hδ 1 0 0 rfl) (leftAnodyne_vertexZero 1)).comp
      (isWeakEquivalence_precomp_end hab₂ _ hσ (hδ 1 1 2 rfl))

open sectionArrows in
/-- **The criterion at an initial comma vertex with a Cartesian composite**: the arrows out of
`y` are then compared by a weak equivalence. -/
theorem isWeakEquivalence_pairsPush_outArrows_of_isCartesianEdge [InnerFibration q]
    (hm : SSet.leftFibrations (proj q a b)) (hp : SSet.leftFibrations (proj q a' N))
    (ha : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (a.app _ e)) (ha' : z ≫ a = a') {ε : Z ⊗ Δ[1] ⟶ E}
    (hε₁ : ι₁ ≫ ε = N) (c : pullback (proj q a b) z ⟶ sectionArrows q a' N)
    (hc : c ≫ proj q a' N = pullback.snd _ z) {P : pullback (proj q a b) z ⊗ Δ[2] ⟶ E}
    (hPq : P ≫ q = fst _ _ ≫ pullback.snd _ z ≫ z ≫ a ≫ q)
    (hP₂ : (_ ◁ stdSimplex.δ 2) ≫ P = (β_ _ Δ[1]).hom ≫ arrow (pullback.fst (proj q a b) z))
    (hP₀ : (_ ◁ stdSimplex.δ 0) ≫ P = pullback.snd _ z ▷ Δ[1] ≫ ε)
    (hP₁ : (_ ◁ stdSimplex.δ 1) ≫ P = (β_ _ Δ[1]).hom ≫ arrow c)
    (y : K _⦋0⦌) (g : Δ[0] ⟶ (ihom Δ[1]).obj K) (w : Δ[0] ⟶ Z)
    (hg : SSet.const y = g ≫ source K) (hw : g ≫ target K = w ≫ z)
    (hv : SSet.leftAnodyne (pullback.lift (pullback.lift (𝟙 _) g ((Category.id_comp _).trans hg)) w
      ((pullback.lift_snd_assoc _ _ _ _).trans hw) :
        Δ[0] ⟶ pullback (outArrows (SSet.const y : Δ[0] ⟶ K)).hom z))
    (σ : Δ[2] ⟶ E)
    (hσ₂ : stdSimplex.δ 2 ≫ σ =
      lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ toHomotopy g ≫ b)
    (hσ₀ : stdSimplex.δ 0 ≫ σ = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ w ▷ Δ[1] ≫ ε)
    (hσq : σ ≫ q =
      lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.σ 1) ≫ toHomotopy g ≫ a ≫ q)
    (hσ : SSet.IsCartesianEdge q (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ σ))) :
    HigherCat.IsWeakEquivalence (pairsPush c hc (outArrows (SSet.const y : Δ[0] ⟶ K))) :=
  isWeakEquivalence_pairsPush_outArrows_of_leftAnodyne hm hp c hc y g w hg hw hv
    (isWeakEquivalence_pairsPush_of_isCartesianEdge ha ha' hε₁ c hc hPq hP₂ hP₀ hP₁ _ w
      ((comp_target g).symm.trans hw) σ hσ₂ hσ₀ hσq hσ)

end InfinityCat
