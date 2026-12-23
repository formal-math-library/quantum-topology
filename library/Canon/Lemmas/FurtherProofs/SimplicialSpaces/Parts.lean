import Canon.Lemmas.HigherCat.LoopingComponentwise
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.FullyFaithful

/-!
# Parts of simplicial spaces

A part of a functor from finite sets to simplicial sets consists of the simplices whose points lie
in some of the components.  If the values of the functor glue up to homotopy, so do those of the
part, and the inclusion of the part is a weak equivalence of realisations if these are connected.

## Main definitions

* `FurtherProofs.FiniteSets.IsPart`: the inclusion of a part.

## Main results

* `FurtherProofs.FiniteSets.IsPart.gluesUpToHomotopy`: parts glue.
* `FurtherProofs.FiniteSets.IsPart.isWeakEquivalence_realisationMap`: the realisations.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra SSet.modelCategoryQuillen Limits
open CobordismSingularities.Pullback

namespace FurtherProofs.FiniteSets

/-- The inclusion of a union of components is a Kan fibration. -/
theorem fibration_of_isComponentwiseMono {E D : SSet.{u}} {f : E ⟶ D} (hf : IsComponentwiseMono f) :
    Fibration f := by
  rw [fibration_iff]
  intro K L j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {a b} sq => ?_⟩
  let t : (Δ[n + 1] : SSet.{u}) _⦋n + 1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let y : (Δ[n + 1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm i
  have hy : y ∈ (SSet.horn.{u} (n + 1) i).obj (op ⦋0⦌) := by
    rw [SSet.mem_horn_iff]
    intro h
    obtain ⟨j, hj⟩ := exists_ne i
    rcases Set.eq_univ_iff_forall.1 h j with ⟨l, hl⟩ | h'
    · exact hj (hl.symm.trans (by fin_cases l; rfl))
    · exact hj h'
  have ht : b.app _ t ∈ Set.range (f.app _) :=
    hf.2 _ _ (SimplexCategory.const ⦋0⦌ _ i) ⟨a.app _ ⟨y, hy⟩, by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) ⟨y, hy⟩).trans ?_
      exact (congrArg (b.app _) (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)).trans
        (NatTrans.naturality_apply b _ t)⟩
  have hb : ∀ w, b.app (op ⦋0⦌) w ∈ Set.range (f.app (op ⦋0⦌)) := fun w => by
    obtain ⟨x, hx⟩ := ht
    let θ : op ⦋n + 1⦌ ⟶ op ⦋0⦌ := (SSet.stdSimplex.objEquiv w).op
    refine ⟨E.map θ x, (NatTrans.naturality_apply f θ x).trans ((congrArg (D.map θ) hx).trans
      ((NatTrans.naturality_apply b θ t).symm.trans (congrArg (b.app _) ?_)))⟩
    exact SSet.stdSimplex.ext _ _ fun _ => rfl
  obtain ⟨l, hl⟩ := hf.exists_lift b hb
  exact ⟨⟨l, hf.eq_of_comp (by rw [Category.assoc, hl, sq.w]), hl⟩⟩

section

variable {P E D Y : SSet.{u}} {a : P ⟶ E} {l : P ⟶ Y} {f : E ⟶ D} {g : Y ⟶ D}

/-- A square whose right side is a union of components is a pullback if its left side is the union
of the components that are mapped there. -/
theorem isPullback_of_isComponentwiseMono (hf : IsComponentwiseMono f) (hl : IsComponentwiseMono l)
    (w : a ≫ f = l ≫ g)
    (h : ∀ y, g.app (op ⦋0⦌) y ∈ Set.range (f.app (op ⦋0⦌)) → y ∈ Set.range (l.app (op ⦋0⦌))) :
    IsPullback a l f g := by
  refine .of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app w n, fun x y hxy => hl.1 n hxy.2, fun x y hxy => ?_⟩
  obtain ⟨p, hp⟩ : y ∈ Set.range (l.app n) := by
    refine hl.2 n.unop y (SimplexCategory.const ⦋0⦌ n.unop 0) (h _ ?_)
    refine ⟨E.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x, ?_⟩
    rw [NatTrans.naturality_apply f, hxy]
    exact (NatTrans.naturality_apply g _ y).symm
  refine ⟨p, hf.1 n ?_, hp⟩
  rw [hxy, ← hp]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app w n) p

/-- Unions of components pull back. -/
theorem isComponentwiseMono_of_isPullback (h : IsPullback a l f g) (hf : IsComponentwiseMono f) :
    IsComponentwiseMono l := by
  have h' n := h.app n
  have w n (p : P.obj n) : f.app n (a.app n p) = g.app n (l.app n p) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h.w n) p
  refine ⟨fun n p q e => Types.ext_of_isPullback (h' n) (hf.1 n ?_) e, fun n y v ⟨p, hp⟩ => ?_⟩
  · rw [w, w, e]
  · obtain ⟨x, hx⟩ := hf.2 n (g.app _ y) v ⟨a.app _ p, by
      rw [w, hp]
      exact NatTrans.naturality_apply g v.op y⟩
    obtain ⟨q, -, hq⟩ := Types.exists_of_isPullback (h' _) x y hx
    exact ⟨q, hq⟩

end

/-- A homotopy pullback restricts to components. -/
theorem isHomotopyPullback_of_isComponentwiseMono {W X Y Z W' X' Y' Z' : SSet.{u}} {a : W ⟶ X}
    {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsHomotopyPullback a b f g) {a' : W' ⟶ X'}
    {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {l : W' ⟶ W} {i : X' ⟶ X} {j : Y' ⟶ Y}
    {k : Z' ⟶ Z} (hl : IsComponentwiseMono l) (hi : IsComponentwiseMono i)
    (hj : IsComponentwiseMono j) (hk : IsComponentwiseMono k) (ha : a' ≫ i = l ≫ a)
    (hb : b' ≫ j = l ≫ b) (hf : f' ≫ k = i ≫ f) (hg : g' ≫ k = j ≫ g)
    (hW : ∀ w, a.app (op ⦋0⦌) w ∈ Set.range (i.app (op ⦋0⦌)) →
      b.app (op ⦋0⦌) w ∈ Set.range (j.app (op ⦋0⦌)) → w ∈ Set.range (l.app (op ⦋0⦌))) :
    IsHomotopyPullback a' b' f' g' := by
  have := fibration_of_isComponentwiseMono hi
  have := fibration_of_isComponentwiseMono hj
  have := fibration_of_isComponentwiseMono hk
  let c := pullback.fst b j
  let d := pullback.snd b j
  have hc : IsComponentwiseMono c :=
    isComponentwiseMono_of_isPullback (IsPullback.of_hasPullback b j).flip hj
  have h₁ : IsHomotopyPullback (c ≫ a) d f (j ≫ g) :=
    (isHomotopyPullback_paste_iff h pullback.condition).1 ((isHomotopyPullback_flip_iff _ _ _ _).1
      (isHomotopyPullback_of_fibration (IsPullback.of_hasPullback b j).flip))
  let c' : W' ⟶ pullback b j := pullback.lift l b' hb.symm
  have e : c' ≫ c = l := pullback.lift_fst _ _ _
  have e' n (w : W'.obj n) : c.app n (c'.app n w) = l.app n w :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e n) w
  have hc' : IsComponentwiseMono c' := by
    refine ⟨fun n p q h => hl.1 n (by rw [← e', ← e', h]), fun n y v ⟨p, hp⟩ => ?_⟩
    obtain ⟨q, hq⟩ := hl.2 n (c.app _ y) v ⟨p, by
      rw [← e', hp]
      exact NatTrans.naturality_apply c v.op y⟩
    exact ⟨q, hc.1 _ ((e' _ q).trans hq)⟩
  have sq : IsPullback a' c' i (c ≫ a) := by
    refine isPullback_of_isComponentwiseMono hi hc' (by rw [← Category.assoc, e, ha]) fun y hy => ?_
    obtain ⟨q, hq⟩ := hW _ hy ⟨d.app _ y, (ConcreteCategory.congr_hom
      (NatTrans.congr_app (show c ≫ b = d ≫ j from pullback.condition) (op ⦋0⦌)) y).symm⟩
    exact ⟨q, hc.1 _ ((e' _ q).trans hq)⟩
  have h₂ : IsHomotopyPullback (c' ≫ d) a' (j ≫ g) (i ≫ f) :=
    (isHomotopyPullback_paste_iff ((isHomotopyPullback_flip_iff _ _ _ _).1 h₁) sq.w.symm).1
      ((isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_of_fibration sq))
  have h₃ : IsHomotopyPullback (𝟙 X') f' (f' ≫ k) k :=
    (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_of_fibration
      (isPullback_of_isComponentwiseMono hk ⟨fun _ _ _ h => h, fun _ y _ _ => ⟨y, rfl⟩⟩
        (Category.id_comp _).symm fun y _ => ⟨y, rfl⟩))
  have w : a' ≫ f' = b' ≫ g' := hk.eq_of_comp (by
    rw [Category.assoc, hf, reassoc_of% ha, h.w, Category.assoc, hg, reassoc_of% hb])
  rw [isHomotopyPullback_paste_iff h₃ w, Category.comp_id, hf, hg]
  exact (isHomotopyPullback_flip_iff _ _ _ _).1 ((pullback.lift_snd _ _ _ : c' ≫ d = b') ▸ h₂)

variable {A B : FiniteSetsᵒᵖ ⥤ SSet.{u}} (η : A ⟶ B)

/-- A map of simplicial spaces is a part if its values are the simplices whose points lie in some of
the components. -/
structure IsPart (η : A ⟶ B) : Prop where
  isComponentwiseMono : ∀ S, IsComponentwiseMono (η.app S)
  mem_range : ∀ (S : FiniteSets) (x : (B.obj (op S)) _⦋0⦌),
    (∀ i, (B.map (point i).op).app _ x ∈ Set.range ((η.app (op ⟨0⟩)).app (op ⦋0⦌))) →
      x ∈ Set.range ((η.app (op S)).app (op ⦋0⦌))

/-- The points of the simplices in the image lie in it. -/
theorem point_mem {S : FiniteSets} {x : (B.obj (op S)) _⦋0⦌}
    (hx : x ∈ Set.range ((η.app (op S)).app (op ⦋0⦌))) (i) :
    (B.map (point i).op).app _ x ∈ Set.range ((η.app (op ⟨0⟩)).app (op ⦋0⦌)) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨(A.map (point i).op).app _ y, ConcreteCategory.congr_hom (NatTrans.congr_app
    (η.naturality _) _) y⟩

namespace IsPart

/-- The first of two inclusions whose composite is a part. -/
theorem of_comp {C : FiniteSetsᵒᵖ ⥤ SSet.{u}} {η : A ⟶ B} {θ : B ⟶ C} (h : IsPart (η ≫ θ))
    (hθ : IsPart θ) : IsPart η where
  isComponentwiseMono S := by
    refine ⟨fun n x y e => (h.isComponentwiseMono S).1 n (congrArg ((θ.app S).app n) e),
      fun n s v ⟨t, ht⟩ => ?_⟩
    obtain ⟨y, hy⟩ := (h.isComponentwiseMono S).2 n ((θ.app S).app _ s) v
      ⟨t, (congrArg ((θ.app S).app _) ht).trans (NatTrans.naturality_apply (θ.app S) v.op s)⟩
    exact ⟨y, (hθ.isComponentwiseMono S).1 _ hy⟩
  mem_range S x hx := by
    obtain ⟨y, hy⟩ := h.mem_range S ((θ.app (op S)).app _ x) fun i => by
      obtain ⟨z, hz⟩ := hx i
      exact ⟨z, (congrArg ((θ.app _).app _) hz).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (θ.naturality (point i).op) _) x)⟩
    exact ⟨y, (hθ.isComponentwiseMono _).1 _ hy⟩

variable {η : A ⟶ B} (h : IsPart η)

include h

/-- **Parts glue.** -/
theorem gluesUpToHomotopy (hB : GluesUpToHomotopy B) : GluesUpToHomotopy A := fun n i =>
  isHomotopyPullback_of_isComponentwiseMono (hB n i) (h.isComponentwiseMono _)
    (h.isComponentwiseMono _) (h.isComponentwiseMono _) (h.isComponentwiseMono _) (η.naturality _)
    (η.naturality _) (η.naturality _) (η.naturality _) fun w hw hw' => h.mem_range _ _ fun j => by
      refine Fin.lastCases ?_ (fun j => ?_) j
      · have := point_mem η hw' 1
        rwa [map_map_apply] at this
      · have := point_mem η hw j
        rwa [map_map_apply] at this

/-- **The inclusion of a part** is a weak equivalence if both are connected. -/
theorem isWeakEquivalence_realisationMap (hB : GluesUpToHomotopy B)
    [Subsingleton (SSet.π₀ (realisation A))] [Subsingleton (SSet.π₀ (realisation B))]
    (x : (A.obj (op ⟨0⟩)) _⦋0⦌) : IsWeakEquivalence (realisationMap η) := by
  have hh := (h.isComponentwiseMono (op ⟨0⟩)).tensorHom (h.isComponentwiseMono (op ⟨0⟩))
  have := fibration_of_isComponentwiseMono hh
  refine FiniteSets.isWeakEquivalence_realisationMap η (h.gluesUpToHomotopy hB) hB
    ((isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_of_fibration
      (isPullback_of_isComponentwiseMono hh (h.isComponentwiseMono _) ?_ fun y hy => ?_))) x
  · ext : 1
    · simp
    · simp
  · obtain ⟨z, hz⟩ := hy
    refine h.mem_range _ _ fun (i : Fin 2) => ?_
    match i with
    | 0 => exact ⟨z.1, congrArg Prod.fst hz⟩
    | 1 => exact ⟨z.2, congrArg Prod.snd hz⟩

end IsPart

/-- Vertices of the value at a point that are joined there are joined in the realisation. -/
theorem π₀_mk_eq_of_zero {x y : (A.obj (op ⟨0⟩)) _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    SSet.π₀.mk (X := realisation A) x = SSet.π₀.mk (X := realisation A) y := by
  have e : (toZero ⟨0⟩ : (⟨0⟩ : FiniteSets) ⟶ ⟨0⟩) = 𝟙 _ :=
    funext fun _ => Subsingleton.elim (α := Fin 1) _ _
  have key (x : (A.obj (op ⟨0⟩)) _⦋0⦌) :
      SSet.mapπ₀ (ofPoint A) (SSet.π₀.mk x) = SSet.π₀.mk (X := realisation A) x := by
    refine (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)
    exact (congrArg (fun f => (A.map (Quiver.Hom.op f)).app (op ⦋0⦌) x) e).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id (op ⟨0⟩)) (op ⦋0⦌)) x)
  rw [← key, h, key]

/-- The realisation is connected if the value at a point is. -/
theorem subsingleton_realisation [Subsingleton (SSet.π₀ (A.obj (op ⟨0⟩)))] :
    Subsingleton (SSet.π₀ (realisation A)) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
  exact π₀_mk_eq_of_zero (A := A) (Subsingleton.elim _ _)

end FurtherProofs.FiniteSets
