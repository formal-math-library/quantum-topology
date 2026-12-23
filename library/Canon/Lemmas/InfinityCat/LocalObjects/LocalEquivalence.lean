import Canon.Lemmas.InfinityCat.LocalObjects.Calculus
import Canon.Lemmas.InfinityCat.LocalObjects.UnderObjects
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Logic.Small.Set

/-!
# Local equivalences out of an object

For a set `S` of edges of `C`, a map to `C` is local for `S` if it lifts homotopies from the end
`1`, lifts colimit cocones of small diagrams from their diagrams and is orthogonal to `S`; the
fat slices over the `S`-local objects are examples.  An edge is a local equivalence if it is
orthogonal to all of them.  The local equivalences out of an object are closed under colimits of
small diagrams: such a diagram has a cocone whose vertex is a local equivalence (compare Lurie,
*Higher topos theory*, Proposition 5.5.4.15).

## Main definitions and results

* `InfinityCat.IsLocalFor`, `InfinityCat.IsLocalEquiv`.
* `InfinityCat.isLocalFor_altSliceOver_forget`: fat slices over local objects.
* `InfinityCat.exists_cocone_altSliceUnder`: the cocone.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

variable {R C A U : SSet.{u}}

/-- A map `π` to `C` is local for a set `S` of edges: it lifts homotopies from the end `1`, the
diagram of a colimit cocone of small shape is orthogonal in its cone, and every edge in `S` is
orthogonal at its source. -/
structure IsLocalFor (S : Set (C _⦋1⦌)) (π : R ⟶ C) : Prop where
  lifts : LiftsHomotopiesFromOne π
  base : ∀ (U : SSet.{u}) (_ : ∀ d, Small.{w} (U.obj d)) (h : U ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌)
    (hh : IsColimitCocone h x), IsOrth π (coneDesc h x hh.1) (coneBase U)
  edge : ∀ s ∈ S, IsOrth π (SSet.yonedaEquiv.symm s)
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])

/-- An edge is a local equivalence for `S` if it is orthogonal at its source to all maps that are
local for `S`. -/
def IsLocalEquiv (S : Set (C _⦋1⦌)) (e : Δ[1] ⟶ C) : Prop :=
  ∀ ⦃R : SSet.{u}⦄ (π : R ⟶ C), IsLocalFor.{w} S π →
    IsOrth π e (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])

/-- The fat slice over an object to which the edges in `S` are orthogonal is local for `S`. -/
theorem isLocalFor_altSliceOver_forget [Quasicategory C] {S : Set (C _⦋1⦌)} (z : C _⦋0⦌)
    (hz : ∀ s ∈ S, IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
      (SSet.yonedaEquiv.symm s) (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    IsLocalFor.{w} S (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)) :=
  ⟨.altSliceOver_forget z, fun _ _ h x hh => isOrth_coneBase h x hh hh.1 z, hz⟩

/-- Degenerate edges are local equivalences. -/
theorem isLocalEquiv_const (S : Set (C _⦋1⦌)) (x : C _⦋0⦌) :
    IsLocalEquiv.{w} S (SSet.const x : Δ[1] ⟶ C) :=
  fun _ _ hπ => hπ.lifts.isOrth_const_zero_const x

/-- A pushout of simplicial sets with small sets of simplices has small sets of simplices. -/
theorem small_obj_pushout {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : X ⟶ Z)
    (hY : ∀ d, Small.{w} (Y.obj d)) (hZ : ∀ d, Small.{w} (Z.obj d)) (d : SimplexCategoryᵒᵖ) :
    Small.{w} ((pushout f g).obj d) := by
  have := hY d
  have := hZ d
  refine small_of_surjective
    (f := Sum.elim ((pushout.inl f g).app d) ((pushout.inr f g).app d)) fun y => ?_
  obtain ⟨x, hx⟩ | ⟨x, hx⟩ := Types.eq_or_eq_of_isPushout
    ((IsPushout.of_hasPushout f g).map ((CategoryTheory.evaluation _ _).obj d)) y
  · exact ⟨.inl x, hx⟩
  · exact ⟨.inr x, hx⟩

/-- Products of simplicial sets with small sets of simplices have small sets of simplices. -/
theorem small_obj_tensor {X Y : SSet.{u}} (hX : ∀ d, Small.{w} (X.obj d))
    (hY : ∀ d, Small.{w} (Y.obj d)) (d : SimplexCategoryᵒᵖ) : Small.{w} ((X ⊗ Y).obj d) := by
  have := hX d
  have := hY d
  exact inferInstanceAs (Small.{w} (X.obj d × Y.obj d))

/-- Simplices have small sets of simplices. -/
theorem small_obj_stdSimplex (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    Small.{w} ((Δ[n] : SSet.{u}).obj d) :=
  small_of_injective stdSimplex.objEquiv.injective

/-- A small diagram of local equivalences out of `x` has a cocone among them. -/
theorem exists_cocone_altSliceUnder [Quasicategory C] {S : Set (C _⦋1⦌)}
    (hC : ∀ U : SSet.{u}, (∀ d, Small.{w} (U.obj d)) → HasColimitsOfShape U C) {x : C _⦋0⦌}
    (hA : ∀ d, Small.{w} (A.obj d)) (f : A ⟶ altSliceUnder x)
    (hf : ∀ a : A _⦋0⦌, IsLocalEquiv.{w} S (altSliceUnder.edge (f.app _ a))) :
    ∃ (v : (altSliceUnder x) _⦋0⦌) (L : A ⊗ Δ[1] ⟶ altSliceUnder x),
      IsLocalEquiv.{w} S (altSliceUnder.edge v) ∧ ι₀ ≫ L = f ∧ ι₁ ≫ L = SSet.const v := by
  obtain ⟨G, hG₀, rfl⟩ := altSliceUnder.exists_mk_eq f
  let toPt := stdSimplex.isTerminalObj₀.from A
  let U : SSet.{u} := pushout (ι₀ : A ⟶ A ⊗ Δ[1]) toPt
  let q : U ⟶ C := pushout.desc G (SSet.const x) (by rw [hG₀, comp_const])
  let inlU : A ⊗ Δ[1] ⟶ U := pushout.inl _ _
  let k : U _⦋0⦌ := (pushout.inr (ι₀ : A ⟶ A ⊗ Δ[1]) toPt).app _ (stdSimplex.obj₀Equiv.symm 0)
  have hk : (pushout.inr (ι₀ : A ⟶ A ⊗ Δ[1]) toPt) = SSet.const k :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans ((congrArg SSet.yonedaEquiv.symm
      (congrArg ((pushout.inr (ι₀ : A ⟶ A ⊗ Δ[1]) toPt).app _)
        (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))).trans
      (yonedaEquiv_symm_zero _))
  have hU : ∀ d, Small.{w} (U.obj d) := fun d =>
    small_obj_pushout _ _ (small_obj_tensor hA (small_obj_stdSimplex 1))
      (small_obj_stdSimplex 0) d
  obtain ⟨h, y, hh₀, hh⟩ := hC U hU q
  let leg : Δ[1] ⟶ C := lift (SSet.const k) (𝟙 Δ[1]) ≫ h
  have hleg : coneEdge k ≫ coneDesc h y hh.1 = leg := by
    rw [coneEdge, coneDesc, Category.assoc, pushout.inl_desc]
  have hlegE : IsLocalEquiv.{w} S leg := fun R π hπ => by
    rw [← hleg]
    refine IsOrth.leg hπ.lifts k _ ?_ (hπ.base U hU h y hh)
    rw [coneBase_coneDesc, hh₀, ← hk]
    refine IsOrth.of_isPushout (IsPushout.of_hasPushout (ι₀ : A ⟶ A ⊗ Δ[1]) toPt).flip ?_
    rw [pushout.inl_desc]
    refine hπ.lifts.isOrth_ι₀ G fun a => ?_
    rw [← altSliceUnder.edge_mk G hG₀ a]
    exact hf a π hπ
  -- the square of the colimit cocone
  let Sq : (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := inlU ▷ Δ[1] ≫ h
  have hSq₀ : ι₀ ≫ Sq = G := by
    simp only [Sq, inlU]
    rw [ι₀_comp_assoc, hh₀, pushout.inl_desc]
  have hSq₁ : ι₁ ≫ Sq = SSet.const y := by
    simp only [Sq]
    rw [ι₁_comp_assoc, hh.1, comp_const]
  have hpt : ∀ d (a : A.obj d), inlU.app d (a, endSimplex d 0) =
      (SSet.const k : A ⟶ U).app d a := fun d a => by
    refine (congrArg (fun φ : A ⟶ U => φ.app d a)
      (pushout.condition (f := (ι₀ : A ⟶ A ⊗ Δ[1])) (g := toPt))).trans ?_
    rw [hk]
    rfl
  have hSqleg : ∀ d (a : A.obj d) (t : (Δ[1] : SSet.{u}).obj d),
      Sq.app d ((a, endSimplex d 0), t) = leg.app d t := fun d a t =>
    congrArg (fun z => h.app d (z, t)) (hpt d a)
  have hG0 : ∀ d (a : A.obj d), G.app d (a, endSimplex d 0) =
      (SSet.const x : A ⟶ C).app d a := fun d a =>
    congrArg (fun φ : A ⟶ C => φ.app d a) hG₀
  have hSq0 : ∀ d (z : (A ⊗ Δ[1]).obj d), Sq.app d (z, endSimplex d 0) = G.app d z := fun d z =>
    congrArg (fun φ : A ⊗ Δ[1] ⟶ C => φ.app d z) hSq₀
  have hSq1 : ∀ d (z : (A ⊗ Δ[1]).obj d), Sq.app d (z, endSimplex d 1) =
      (SSet.const y : A ⊗ Δ[1] ⟶ C).app d z := fun d z =>
    congrArg (fun φ : A ⊗ Δ[1] ⟶ C => φ.app d z) hSq₁
  have hmeet : ∀ d (t : (Δ[1] : SSet.{u}).obj d),
      (∀ i, altSliceUnder.intervalMeet.app d (endSimplex d i, t) =
        if i = 0 then endSimplex d 0 else t) ∧
      (∀ i, altSliceUnder.intervalMeet.app d (t, endSimplex d i) =
        if i = 0 then endSimplex d 0 else t) ∧
      altSliceUnder.intervalMeet.app d (t, t) = t := fun d t => by
    refine ⟨fun i => ?_, fun i => ?_, stdSimplex.ext _ _ fun l => min_self _⟩
    all_goals fin_cases i
    all_goals refine stdSimplex.ext _ _ fun l => ?_
    · exact min_eq_left (Fin.zero_le (stdSimplex.asOrderHom t l))
    · exact min_eq_right (Fin.le_last (stdSimplex.asOrderHom t l))
    · exact min_eq_right (Fin.zero_le (stdSimplex.asOrderHom t l))
    · exact min_eq_left (Fin.le_last (stdSimplex.asOrderHom t l))
  let B : SSet.{u} := A ⊗ Δ[1]
  let ω₁ : B ⊗ Δ[1] ⟶ C := lift (lift (fst _ _ ≫ fst _ _) (snd _ _))
    (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ altSliceUnder.intervalMeet) ≫ Sq
  -- the homotopy on the two ends
  let T : SSet.{u} := Δ[1] ⊗ Δ[1]
  obtain ⟨e⟩ := exists_hom_bot_tensor A (Δ[1] : SSet.{u}) ((ihom T).obj C)
  obtain ⟨K, hK₀, hK₁, -⟩ := exists_glueEnds (⊥ : A.Subcomplex) e
    (curry (lift (snd T A) (fst T A ≫ snd _ _) ≫ G))
    (curry (lift (lift (snd T A) (lift (fst T A ≫ snd _ _) (fst T A ≫ fst _ _) ≫
      altSliceUnder.intervalMeet)) (fst T A ≫ snd _ _) ≫ Sq))
    (by ext d ⟨a, ha⟩; exact ha.elim) (by ext d ⟨a, ha⟩; exact ha.elim)
  let S₀ : B.Subcomplex :=
    (⊥ : A.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let GS : Δ[1] ⊗ ((S₀ : SSet.{u}) ⊗ Δ[1]) ⟶ C :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _) ≫ uncurry K
  have hGS : ∀ d s (z : (S₀ : SSet.{u}).obj d) t, GS.app d (s, (z, t)) =
      ((ihom.ev T).app C).app d ((s, t), K.app d z) := fun d s z t =>
    congrArg (fun φ : T ⊗ (S₀ : SSet.{u}) ⟶ C => φ.app d ((s, t), z)) (uncurry_eq K)
  have hGS₀ : ∀ d s (z : (S₀ : SSet.{u}).obj d) t, z.1.2 = endSimplex d 0 →
      GS.app d (s, (z, t)) = G.app d (z.1.1, t) := fun d s z t hz => by
    rw [hGS, hK₀ d z hz]
    exact ev_app_curry (K := T) _ d (s, t) _
  have hGS₁ : ∀ d s (z : (S₀ : SSet.{u}).obj d) t, z.1.2 = endSimplex d 1 →
      GS.app d (s, (z, t)) =
        Sq.app d ((z.1.1, altSliceUnder.intervalMeet.app d (t, s)), t) := fun d s z t hz => by
    rw [hGS, hK₁ d z hz]
    exact ev_app_curry (K := T) _ d (s, t) _
  have hends : ∀ d (z : (S₀ : SSet.{u}).obj d), ∃ i : Fin 2, z.1.2 = endSimplex d i :=
    fun d z => by
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 z.2
    · exact exists_eq_endSimplex_of_mem_boundary h
    · exact h.elim
  obtain ⟨g, hg₀, hg₁, hgS⟩ := exists_homotopyOnEnds S₀ GS (SSet.const x)
    (lift (lift (snd _ _ ≫ fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
      (snd _ _ ≫ snd _ _) ≫ Sq)
    (fun d s z => by
      obtain ⟨i, hi⟩ := hends d z
      fin_cases i
      · exact (hGS₀ d s z _ hi).trans (hG0 d _)
      · refine (hGS₁ d s z _ hi).trans ?_
        rw [(hmeet d s).1 0, if_pos rfl]
        exact (hSq0 d _).trans (hG0 d _))
    (fun d s z => by
      obtain ⟨i, hi⟩ := hends d z
      fin_cases i
      · refine (hGS₀ d s z _ hi).trans ?_
        change _ = Sq.app d ((z.1.1, endSimplex d 1), z.1.2)
        rw [show z.1.2 = endSimplex d 0 from hi]
        exact (hSq0 d _).symm
      · refine (hGS₁ d s z _ hi).trans ?_
        change _ = Sq.app d ((z.1.1, endSimplex d 1), z.1.2)
        rw [show z.1.2 = endSimplex d 1 from hi]
        exact (hSq1 d _).trans (hSq1 d ((z.1.1, endSimplex d 1) : (A ⊗ Δ[1]).obj d)).symm)
  have hrim : ∀ d (b : (cylinderRim S₀ : SSet.{u}).obj d),
      (∃ i : Fin 2, b.1.2 = endSimplex d i) ∨ b.1.1 ∈ S₀.obj d := fun d b => by
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 b.2
    · exact Or.inl (exists_eq_endSimplex_of_mem_boundary h)
    · exact Or.inr h
  obtain ⟨l, hl, -⟩ := HomInitial.exists_extension_one (cylinderRim S₀)
    (mem_cylinderRim_zero S₀) g ω₁ (by
      ext d ⟨⟨⟨a, r⟩, t⟩, hb⟩
      change g.app d (endSimplex d 1, ⟨((a, r), t), hb⟩) =
        Sq.app d ((a, t), altSliceUnder.intervalMeet.app d (r, t))
      obtain ⟨i, hi⟩ | h := hrim d ⟨((a, r), t), hb⟩
      · dsimp only at hi
        subst hi
        fin_cases i <;> dsimp only
        · refine (hg₀ d _ (a, r)).trans ?_
          change _ = Sq.app d ((a, endSimplex d 0), altSliceUnder.intervalMeet.app d (r, endSimplex d 0))
          rw [(hmeet d r).2.1 0, if_pos rfl]
          exact ((hSq0 d _).trans (hG0 d a)).symm
        · refine (hg₁ d _ (a, r)).trans ?_
          change _ = Sq.app d ((a, endSimplex d 1), altSliceUnder.intervalMeet.app d (r, endSimplex d 1))
          rw [(hmeet d r).2.1 1, if_neg (by decide)]
          rfl
      · refine (hgS d _ ⟨(a, r), h⟩ t).trans ?_
        obtain ⟨i, hi⟩ := hends d ⟨(a, r), h⟩
        dsimp only at hi
        fin_cases i
        · refine (hGS₀ d _ ⟨(a, r), h⟩ t hi).trans ?_
          change G.app d (a, t) = _
          rw [show r = endSimplex d 0 from hi, (hmeet d t).1 0, if_pos rfl]
          exact (hSq0 d _).symm
        · refine (hGS₁ d _ ⟨(a, r), h⟩ t hi).trans ?_
          change Sq.app d ((a, altSliceUnder.intervalMeet.app d (t, endSimplex d 1)), t) = _
          rw [show r = endSimplex d 1 from hi, (hmeet d t).2.1 1, (hmeet d t).1 1,
            if_neg (by decide)])
    (fun n b _ hb => by
      obtain ⟨⟨a, r⟩, t⟩ := b
      let c₀ : SimplexCategoryᵒᵖ := op ⦋0⦌
      let m : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌ := (B ⊗ Δ[1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op ((a, r), t)
      have h1 := (ends_of_not_mem_cylinderRim hb).2.1
      have hm : m.2 = endSimplex c₀ 1 := stdSimplex.ext _ _ fun _ => h1
      refine ⟨Sq.app c₀ ((m.1.1, endSimplex c₀ 1), m.1.2), ?_⟩
      have e₁ : (lift (𝟙 Δ[1]) (SSet.const (⟨m, mem_cylinderRim_zero S₀ m⟩ :
          (cylinderRim S₀ : SSet.{u}) _⦋0⦌)) ≫ g) =
          SSet.const (Sq.app c₀ ((m.1.1, endSimplex c₀ 1), m.1.2)) := by
        ext d s
        let pr : c₀ ⟶ d := (SimplexCategory.const d.unop ⦋0⦌ 0).op
        change g.app d (s, (cylinderRim S₀ : SSet.{u}).map pr
          ⟨m, mem_cylinderRim_zero S₀ m⟩) = C.map pr (Sq.app c₀ ((m.1.1, endSimplex c₀ 1), m.1.2))
        have he : (cylinderRim S₀ : SSet.{u}).map pr ⟨m, mem_cylinderRim_zero S₀ m⟩ =
            ⟨(B.map pr m.1, endSimplex d 1), end_mem_cylinderRim S₀ d _ 1⟩ := by
          refine Subtype.ext (Prod.ext rfl ?_)
          change (Δ[1] : SSet.{u}).map pr m.2 = _
          rw [hm, map_endSimplex]
        rw [he, hg₁]
        refine Eq.trans ?_ (NatTrans.naturality_apply Sq pr _)
        refine congrArg (Sq.app d) (Prod.ext (Prod.ext rfl ?_) rfl)
        exact (map_endSimplex pr 1).symm
      rw [e₁]
      exact congrArg (fun φ => C.map φ _) (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
  let ω : B ⊗ Δ[1] ⟶ C := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l
  have hω : ∀ d (b : (cylinderRim S₀ : SSet.{u}).obj d),
      ω.app d b.1 = g.app d (endSimplex d 0, b) := fun d b =>
    congrArg (fun φ : Δ[1] ⊗ (cylinderRim S₀ : SSet.{u}) ⟶ C => φ.app d (endSimplex d 0, b)) hl
  have hω₀ : ι₀ ≫ ω = SSet.const x := by
    ext d b
    exact (hω d ⟨(b, endSimplex d 0), end_mem_cylinderRim S₀ d b 0⟩).trans (hg₀ d _ b)
  have hmemS : ∀ d (a : A.obj d) (i : Fin 2), ((a, endSimplex d i) : B.obj d) ∈ S₀.obj d :=
    fun d a i => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  let Gv : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C := snd _ _ ≫ leg
  have hGv : ι₀ ≫ Gv = SSet.const x := by
    have h₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ leg =
        (SSet.const k : Δ[0] ⟶ U) ≫ q := by
      rw [← hh₀, ← Category.assoc, ← Category.assoc]
      rfl
    rw [ι₀_snd_assoc]
    refine h₀.trans ?_
    rw [← hk]
    exact pushout.inr_desc _ _ _
  refine ⟨(altSliceUnder.mk Gv hGv).app _ (stdSimplex.obj₀Equiv.symm 0), altSliceUnder.mk ω hω₀,
    ?_, ?_, ?_⟩
  · rw [altSliceUnder.edge_mk, lift_snd_assoc, Category.id_comp]
    exact hlegE
  · rw [altSliceUnder.comp_mk]
    congr 1
    ext d ⟨a, t⟩
    refine (hω d ⟨((a, endSimplex d 0), t), mem_cylinderRim S₀ (hmemS d a 0) t⟩).trans ?_
    exact (hgS d _ ⟨_, hmemS d a 0⟩ t).trans (hGS₀ d _ _ t rfl)
  · have e₂ : ι₁ ▷ Δ[1] ≫ ω = stdSimplex.isTerminalObj₀.from A ▷ Δ[1] ≫ Gv := by
      ext d ⟨a, t⟩
      refine (hω d ⟨((a, endSimplex d 1), t), mem_cylinderRim S₀ (hmemS d a 1) t⟩).trans ?_
      refine ((hgS d _ ⟨_, hmemS d a 1⟩ t).trans (hGS₁ d _ _ t rfl)).trans ?_
      rw [(hmeet d t).2.1 0, if_pos rfl]
      exact hSqleg d a t
    simp only [altSliceUnder.comp_mk, e₂]
    have hpt' : altSliceUnder.mk Gv hGv = SSet.const ((altSliceUnder.mk Gv hGv).app _
        (stdSimplex.obj₀Equiv.symm 0)) :=
      (SSet.yonedaEquiv.symm_apply_apply _).symm.trans ((congrArg SSet.yonedaEquiv.symm
        (congrArg ((altSliceUnder.mk Gv hGv).app _)
          (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))).trans
        (yonedaEquiv_symm_zero _))
    have := congrArg (stdSimplex.isTerminalObj₀.from A ≫ ·) hpt'
    simp only [altSliceUnder.comp_mk, comp_const] at this
    exact this

end InfinityCat
