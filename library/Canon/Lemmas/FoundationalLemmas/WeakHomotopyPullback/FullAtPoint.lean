import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.SSet.CocycleLoop
import Canon.Lemmas.SSet.CofreeCochains
import Canon.Lemmas.SSet.MappingSpacePoint
import Mathlib.Data.ZMod.Basic

/-!
# A square whose comparison functor is full at the point and not at every simplicial set

The `2`-cocycles with values in `ℤ/2`, a model of `K(ℤ/2, 2)`, are the strict fibre over zero of
the coboundary from `2`-cochains to arbitrary `3`-cochains.  The two simplicial sets of cochains
and the point are contractible Kan complexes, so in a weak homotopy pullback any two maps into the
corner would be joined by an arrow.  At the point this holds.  At the boundary of the
tetrahedron the cocycle of one face is not cohomologous to zero.  So the square is a pullback of
quasi-categories whose comparison functor is conservative at every simplicial set and full at
`Δ[0]`, and it is not a weak homotopy pullback: fullness has to be asked at every simplicial set.

## Main results

* `FoundationalLemmas.FullAtPoint.isPullback_square`
* `FoundationalLemmas.FullAtPoint.full_point`, `FoundationalLemmas.FullAtPoint.isIso_corner`
* `FoundationalLemmas.FullAtPoint.existsUnique_obj`
* `FoundationalLemmas.FullAtPoint.not_full_boundary`
-/

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite SSet
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FoundationalLemmas.FullAtPoint

/-- The `2`-cocycles, the corner of the square. -/
abbrev Corner : SSet.{0} := cocycleSpace (ZMod 2) 2

/-- The `2`-cochains. -/
abbrev TwoCochains : SSet.{0} := cofreeCochains (ZMod 2) (fun _ : Unit => 2)

/-- The `3`-cochains. -/
abbrev ThreeCochains : SSet.{0} := cofreeCochains (ZMod 2) (fun _ : Unit => 3)

/-- The coboundary from `2`-cochains to `3`-cochains. -/
def coboundaryMap : TwoCochains ⟶ ThreeCochains :=
  cofreeCochains.lift fun _ => coboundary (cofreeCochains.gen (deg := fun _ : Unit => 2) ())

/-- The zero cochain, as a map from the point. -/
def zeroPoint : (Δ[0] : SSet.{0}) ⟶ ThreeCochains :=
  cofreeCochains.lift fun _ => 0

/-- The inclusion of the cocycles in the cochains. -/
def cornerToCochains : Corner ⟶ TwoCochains :=
  cofreeCochains.lift fun _ => cocycleSpace.gen

/-- The map from the cocycles to the point. -/
abbrev cornerToPoint : Corner ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Corner

/-- The cocycles are the strict fibre of the coboundary over zero. -/
theorem isPullback_square :
    IsPullback cornerToCochains cornerToPoint coboundaryMap zeroPoint := by
  have hw : cornerToCochains ≫ coboundaryMap = cornerToPoint ≫ zeroPoint := by
    refine cofreeCochains.hom_ext fun i => ?_
    rw [pullCochain_comp, coboundaryMap, cofreeCochains.pullCochain_lift, pullCochain_comp,
      zeroPoint, cofreeCochains.pullCochain_lift, pullCochain_zero]
    exact ((coboundary_pullCochain cornerToCochains
      (cofreeCochains.gen (deg := fun _ : Unit => 2) ())).symm.trans
        (congrArg coboundary (cofreeCochains.pullCochain_lift _ ()))).trans
          cocycleSpace.coboundary_gen
  have hc : ∀ s : PullbackCone coboundaryMap zeroPoint,
      coboundary (pullCochain s.fst (cofreeCochains.gen (deg := fun _ : Unit => 2) ())) = 0 := by
    intro s
    have e := congrArg (fun g : s.pt ⟶ ThreeCochains =>
      pullCochain g (cofreeCochains.gen (deg := fun _ : Unit => 3) ())) s.condition
    simp only [pullCochain_comp, coboundaryMap, zeroPoint, cofreeCochains.pullCochain_lift,
      pullCochain_zero] at e
    rw [coboundary_pullCochain]
    exact e
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => cocycleSpace.lift _ (hc s)) (fun s => ?_)
    (fun s => stdSimplex.isTerminalObj₀.hom_ext _ _) (fun s m hm _ => ?_)⟩⟩
  · refine cofreeCochains.hom_ext fun i => ?_
    rw [pullCochain_comp, cornerToCochains, cofreeCochains.pullCochain_lift,
      cocycleSpace.pullCochain_lift]
  · refine cocycleSpace.hom_ext ?_
    rw [cocycleSpace.pullCochain_lift, ← hm, pullCochain_comp, cornerToCochains,
      cofreeCochains.pullCochain_lift]

/-- The homotopy category of maps into a simplicial set that extends all maps along monomorphisms
has exactly one arrow between any two objects. -/
theorem nonempty_unique_hom_sHom {X : SSet.{0}} [Quasicategory X]
    (hX : ∀ {K L : SSet.{0}} (i : K ⟶ L) [Mono i] (f : K ⟶ X), ∃ g, i ≫ g = f) (A : SSet.{0})
    (z z' : hoFunctor.obj (sHom A X)) : Nonempty (Unique (z ⟶ z')) := by
  let π : X ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from X
  have hπ : trivialFibrations π := by
    intro K L i hi
    have : Mono i := hi
    refine ⟨fun {f _} _ => ?_⟩
    obtain ⟨g, hg⟩ := hX i f
    exact ⟨⟨⟨g, hg, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
  have := SSet.ChainColimit.quasicategory_stdSimplex.{0} 0
  have := trivialFibrations_ihom_map hπ A
  have hEq : (hoFunctor.map ((ihom A).map π)).toFunctor.IsEquivalence :=
    InfinityCat.isEquivalence_hoFunctor_map (InfinityCat.isEquivalence_of_trivialFibration _
      fun n => this _ (MorphismProperty.monomorphisms.infer_property _))
  let e : (ihom A).obj (Δ[0] : SSet.{0}) ≅ Δ[0] :=
    (IsTerminal.isTerminalObj (ihom A) _ stdSimplex.isTerminalObj₀).uniqueUpToIso
      stdSimplex.isTerminalObj₀
  let Φ := (hoFunctor.map ((ihom A).map π)).toFunctor ⋙
    (Cat.equivOfIso (hoFunctor.mapIso e)).functor
  have hobj : Φ.obj z = Φ.obj z' := by
    obtain ⟨a, ha⟩ := HomotopyCategory.mk_surjective (Φ.obj z)
    obtain ⟨b, hb⟩ := HomotopyCategory.mk_surjective (Φ.obj z')
    rw [← ha, ← hb]
    exact congrArg _ ((subsingleton_stdSimplex_zero _).elim _ _)
  exact ⟨{ default := Φ.preimage (eqToHom hobj)
           uniq := fun f => Φ.map_injective
            ((inferInstance : ∀ (a b : ((truncation 2).obj (Δ[0] : SSet.{0})).HomotopyCategory),
              Subsingleton (a ⟶ b)) _ _ |>.elim _ _) }⟩

/-- Between two objects of the homotopy category of maps into cochains there is one arrow. -/
theorem nonempty_unique_hom_cochains (deg : Unit → ℕ) (A : SSet.{0})
    (z z' : hoFunctor.obj (sHom A (cofreeCochains (ZMod 2) deg))) :
    Nonempty (Unique (z ⟶ z')) :=
  have := cofreeCochains.kanComplex (A := ZMod 2) (deg := deg)
  nonempty_unique_hom_sHom (fun i _ f => cofreeCochains.exists_extension i f) A z z'

/-- Between two objects of the homotopy category of maps into the point there is one arrow. -/
theorem nonempty_unique_hom_point (A : SSet.{0}) (z z' : hoFunctor.obj (sHom A (Δ[0] : SSet.{0}))) :
    Nonempty (Unique (z ⟶ z')) :=
  have := SSet.ChainColimit.quasicategory_stdSimplex.{0} 0
  nonempty_unique_hom_sHom
    (fun {_ L} _ _ _ => ⟨stdSimplex.isTerminalObj₀.from L, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
    A z z'

/-- Every arrow of the homotopy category of maps into the cocycles is invertible. -/
theorem isIso_corner (A : SSet.{0}) {z z' : hoFunctor.obj (sHom A Corner)} (w : z ⟶ z') :
    IsIso w := by
  have := cocycleSpace.kanComplex (ZMod 2) 2
  have hK : KanComplex (sHom A Corner) := inferInstanceAs (KanComplex ((ihom A).obj Corner))
  obtain ⟨a, rfl⟩ := z.mk_surjective
  obtain ⟨b, rfl⟩ := z'.mk_surjective
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := sHom A Corner) (x := a) (y := b) w
  obtain ⟨g, g', ⟨s⟩, ⟨t⟩⟩ := InfinityCat.isInvertibleEdge_of_kanComplex e
  exact (isInvertibleEdge_iff_isIso_homMk e).1 (isInvertibleEdge_of_left_right e s t)

/-- The cocycles form a quasi-category. -/
theorem quasicategory_corner : Quasicategory Corner :=
  have := cocycleSpace.kanComplex (ZMod 2) 2
  inferInstance

/-- The coboundary of a `1`-cochain of the cylinder on the point, as an edge of cocycles. -/
def pathEdge (ω : ((Δ[0] : SSet.{0}) ⊗ Δ[1]) _⦋1⦌ → ZMod 2) : (Δ[1] : SSet.{0}) ⟶ Corner :=
  lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
    cocycleSpace.lift (coboundary ω) (coboundary_coboundary ω)

/-- The two ends of a path of cocycles. -/
theorem δ_pathEdge (ω : ((Δ[0] : SSet.{0}) ⊗ Δ[1]) _⦋1⦌ → ZMod 2) :
    stdSimplex.δ (1 : Fin 2) ≫ pathEdge ω =
        cocycleSpace.lift (coboundary (pullCochain ι₀ ω)) (coboundary_coboundary _) ∧
      stdSimplex.δ (0 : Fin 2) ≫ pathEdge ω =
        cocycleSpace.lift (coboundary (pullCochain ι₁ ω)) (coboundary_coboundary _) := by
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫
      lift (stdSimplex.isTerminalObj₀.from _) (𝟙 (Δ[1] : SSet.{0})) =
      (ι₀ : (Δ[0] : SSet.{0}) ⟶ _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, lift_snd, Category.comp_id, ι₀_snd]
    exact SSet.stdSimplex.δ_one_eq_const
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫
      lift (stdSimplex.isTerminalObj₀.from _) (𝟙 (Δ[1] : SSet.{0})) =
      (ι₁ : (Δ[0] : SSet.{0}) ⟶ _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, lift_snd, Category.comp_id, ι₁_snd]
    exact SSet.stdSimplex.δ_zero_eq_const
  constructor
  · rw [pathEdge, reassoc_of% h₀]
    exact cocycleSpace.hom_ext (by
      rw [pullCochain_comp, cocycleSpace.pullCochain_lift, cocycleSpace.pullCochain_lift,
        coboundary_pullCochain])
  · rw [pathEdge, reassoc_of% h₁]
    exact cocycleSpace.hom_ext (by
      rw [pullCochain_comp, cocycleSpace.pullCochain_lift, cocycleSpace.pullCochain_lift,
        coboundary_pullCochain])

/-- Any two vertices of the cocycles are joined by an arrow of the homotopy category. -/
theorem nonempty_hom_corner (a b : Corner _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (V := (truncation 2).obj Corner) a ⟶ HomotopyCategory.mk b) := by
  have key : ∀ x : Corner _⦋0⦌, ∃ e : (Δ[0] : SSet.{0}) _⦋1⦌ → ZMod 2,
      cocycleSpace.lift (coboundary e) (coboundary_coboundary e) =
          SSet.yonedaEquiv.symm x := fun x => by
    obtain ⟨e, he⟩ := exists_coboundary_eq_of_stdSimplex
      (pullCochain (SSet.yonedaEquiv.symm x) cocycleSpace.gen)
      (cocycleSpace.coboundary_pullCochain_gen _)
    exact ⟨e, cocycleSpace.hom_ext (by rw [cocycleSpace.pullCochain_lift, he])⟩
  obtain ⟨ea, ha⟩ := key a
  obtain ⟨eb, hb⟩ := key b
  let ω := pullCochain (fst (Δ[0] : SSet.{0}) Δ[1]) ea + coneCochain (eb - ea)
  have h := δ_pathEdge ω
  have h0 : pullCochain ι₀ ω = ea := by
    change pullCochain ι₀ (pullCochain (fst _ _) ea) + pullCochain ι₀ (coneCochain (eb - ea)) = ea
    rw [pullCochain_ι₀_coneCochain, ← pullCochain_comp, ι₀_fst, pullCochain_id, add_zero]
  have h1 : pullCochain ι₁ ω = eb := by
    change pullCochain ι₁ (pullCochain (fst _ _) ea) + pullCochain ι₁ (coneCochain (eb - ea)) = eb
    rw [pullCochain_ι₁_coneCochain, ← pullCochain_comp, ι₁_fst, pullCochain_id,
      add_sub_cancel]
  simp only [h0, h1, ha, hb] at h
  refine ⟨HomotopyCategory.homMk (Edge.mk (SSet.yonedaEquiv (pathEdge ω)) ?_ ?_).toTruncated⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h.1, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h.2, Equiv.apply_symm_apply]

/-- **At the point the comparison functor of the square is full.** -/
theorem full_point {z z' : hoFunctor.obj (sHom Δ[0] Corner)}
    (u : (hoEHomMap Δ[0] cornerToCochains).obj z ⟶ (hoEHomMap Δ[0] cornerToCochains).obj z')
    (v : (hoEHomMap Δ[0] cornerToPoint).obj z ⟶ (hoEHomMap Δ[0] cornerToPoint).obj z') :
    ∃ w : z ⟶ z', (hoEHomMap Δ[0] cornerToCochains).map w = u ∧
      (hoEHomMap Δ[0] cornerToPoint).map w = v := by
  let Θ := Cat.equivOfIso (hoFunctor.mapIso (sHomStdSimplexZeroIso Corner))
  obtain ⟨a, ha⟩ := HomotopyCategory.mk_surjective (Θ.functor.obj z)
  obtain ⟨b, hb⟩ := HomotopyCategory.mk_surjective (Θ.functor.obj z')
  obtain ⟨g⟩ := nonempty_hom_corner a b
  obtain ⟨hu⟩ := nonempty_unique_hom_cochains _ Δ[0] _ _
  obtain ⟨hv⟩ := nonempty_unique_hom_point Δ[0] _ _
  exact ⟨Θ.functor.preimage (eqToHom ha.symm ≫ g ≫ eqToHom hb),
    (hu.uniq _).trans (hu.uniq u).symm, (hv.uniq _).trans (hv.uniq v).symm⟩

/-- The cochain of a map from `A` to the cocycles, at a vertex of the mapping space. -/
def vertexCochain {A : SSet.{0}} (a : (sHom A Corner) _⦋0⦌) : A _⦋2⦌ → ZMod 2 :=
  pullCochain (lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm a)) cocycleSpace.gen

/-- The vertex of the mapping space given by a map. -/
def vertex {A X : SSet.{0}} (φ : A ⟶ X) : (sHom A X) _⦋0⦌ :=
  SSet.yonedaEquiv (MonoidalClosed.curry (fst A Δ[0] ≫ φ))

/-- The cochain at the vertex of a map is the cocycle of the map. -/
theorem vertexCochain_vertex {A : SSet.{0}} (φ : A ⟶ Corner) :
    vertexCochain (vertex φ) = pullCochain φ cocycleSpace.gen := by
  rw [vertexCochain, vertex]
  erw [Equiv.symm_apply_apply, uncurry_curry]
  rw [lift_fst_assoc, Category.id_comp]

/-- The classes of `2`-cochains modulo coboundaries. -/
abbrev Classes (A : SSet.{0}) : Type :=
  (A _⦋2⦌ → ZMod 2) ⧸ (coboundaryHom (A := ZMod 2) A 1).range

/-- An edge of the mapping space joins cohomologous cocycles. -/
theorem class_eq_of_edge {A : SSet.{0}} {a b : (sHom A Corner) _⦋0⦌} (e : Edge a b) :
    (QuotientAddGroup.mk (vertexCochain a) : Classes A) =
      QuotientAddGroup.mk (vertexCochain b) := by
  let h : A ⊗ Δ[1] ⟶ Corner := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge)
  have key : ∀ (j : Fin 2), lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm ((sHom A Corner).δ j e.edge)) =
      lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ j) ≫ h := by
    intro j
    have e' : SSet.yonedaEquiv.symm ((sHom A Corner).δ j e.edge) =
        stdSimplex.δ j ≫ SSet.yonedaEquiv.symm e.edge :=
      (stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm
    refine (congrArg (fun k => lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
      MonoidalClosed.uncurry k) e').trans ?_
    refine (congrArg (lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫ ·)
      (uncurry_natural_left _ _)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) (lift_whiskerLeft _ _ _))
  have h0 : lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ (1 : Fin 2)) =
      (ι₀ : A ⟶ A ⊗ Δ[1]) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, ι₀_fst]) ?_
    rw [lift_snd, ι₀_snd, SSet.stdSimplex.δ_one_eq_const, comp_const]
  have h1 : lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ (0 : Fin 2)) =
      (ι₁ : A ⟶ A ⊗ Δ[1]) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, ι₁_fst]) ?_
    rw [lift_snd, ι₁_snd, SSet.stdSimplex.δ_zero_eq_const, comp_const]
  have ha : vertexCochain a = pullCochain ι₀ (pullCochain h cocycleSpace.gen) := by
    rw [← pullCochain_comp, ← h0, ← key, e.src_eq]
    rfl
  have hb : vertexCochain b = pullCochain ι₁ (pullCochain h cocycleSpace.gen) := by
    rw [← pullCochain_comp, ← h1, ← key, e.tgt_eq]
    rfl
  refine QuotientAddGroup.eq.2 ⟨prismCochain (pullCochain h cocycleSpace.gen), ?_⟩
  rw [coboundaryHom_apply, coboundary_prismCochain, cocycleSpace.coboundary_pullCochain_gen,
    prismCochain_zero, sub_zero, ← ha, ← hb, neg_add_eq_sub]

/-- A function on vertices that takes equal values at the ends of every edge takes equal values
at the ends of every arrow of the homotopy category. -/
theorem eq_of_hom {V : SSet.{0}} {T : Type} (cls : V _⦋0⦌ → T)
    (hcls : ∀ {x y : V _⦋0⦌}, Edge x y → cls x = cls y) {x y : V _⦋0⦌}
    (w : HomotopyCategory.mk (V := (truncation 2).obj V) x ⟶ HomotopyCategory.mk y) :
    cls x = cls y := by
  let L : ((truncation 2).obj V).HomotopyCategory ⥤ Discrete T :=
    Truncated.HomotopyCategory.lift (fun x => Discrete.mk (cls x))
      (fun {x y} e => eqToHom (congrArg Discrete.mk (hcls (Edge.ofTruncated e))))
      (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
  exact Discrete.eq_of_hom (L.map w)

/-- The cochain of the boundary of the tetrahedron that is `1` on the face `123` alone. -/
def faceCochain (t : (Δ[3] : SSet.{0}) _⦋2⦌) : ZMod 2 :=
  if stdSimplex.asOrderHom t 0 = 1 ∧ stdSimplex.asOrderHom t 1 = 2 ∧
    stdSimplex.asOrderHom t 2 = 3 then 1 else 0

/-- On the boundary of the tetrahedron the cochain of a face is a cocycle. -/
theorem coboundary_faceCochain :
    coboundary (pullCochain (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).ι faceCochain) = 0 := by
  funext τ
  obtain ⟨τ, hτ⟩ := τ
  rw [coboundary_pullCochain]
  change coboundary faceCochain τ = 0
  let t := stdSimplex.asOrderHom τ
  have hmem : ¬ (t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 2 ∧ t 3 = 3) := by
    rintro ⟨h0, h1, h2, h3⟩
    refine hτ fun k => ?_
    fin_cases k
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
  let g : Fin 4 → Fin 4 → Fin 4 → ZMod 2 :=
    fun a b c => if a = 1 ∧ b = 2 ∧ c = 3 then 1 else 0
  have key : ∀ a b c d : Fin 4, a ≤ b → b ≤ c → c ≤ d → ¬ (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) →
      g b c d + -g a c d + g a b d + -g a b c = 0 := by decide
  refine Eq.trans ?_ (key (t 0) (t 1) (t 2) (t 3) (t.monotone (by decide))
    (t.monotone (by decide)) (t.monotone (by decide)) hmem)
  change ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • faceCochain ((Δ[3] : SSet.{0}).δ j τ) = _
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    pow_zero, pow_one, even_two.neg_one_pow, (by norm_num : (-1 : ℤ) ^ 3 = -1), one_smul,
    neg_smul]
  rfl

/-- The cocycle of a face of the tetrahedron is not a coboundary on the boundary. -/
theorem not_coboundary_faceCochain
    (e : (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).toSSet _⦋1⦌ → ZMod 2) :
    coboundary e ≠ pullCochain (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).ι faceCochain := by
  intro he
  have hall : ∀ x : (Δ[3] : SSet.{0}) _⦋1⦌,
      x ∈ (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).obj _ := fun x hs => by
    have := Fintype.card_le_of_surjective _ hs
    simp at this
  let E : (Δ[3] : SSet.{0}) _⦋1⦌ → ZMod 2 := fun x => e ⟨x, hall x⟩
  have hE : pullCochain (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).ι (coboundary E) =
      pullCochain (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).ι faceCochain :=
    ((coboundary_pullCochain _ E).symm).trans he
  let top : (Δ[3] : SSet.{0}) _⦋3⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋3⦌)
  have hface : ∀ j : Fin 4, coboundary E ((Δ[3] : SSet.{0}).δ j top) =
      faceCochain ((Δ[3] : SSet.{0}).δ j top) := fun j =>
    congrFun hE ⟨_, fun hs => by
      have := Fintype.card_le_of_surjective _ hs
      simp at this⟩
  have h := congrFun (coboundary_coboundary E) top
  change ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • coboundary E ((Δ[3] : SSet.{0}).δ j top) = 0 at h
  simp only [hface] at h
  exact absurd h (by decide)

/-- **At the boundary of the tetrahedron the comparison functor of the square is not full.** -/
theorem not_full_boundary :
    ¬ ∀ {z z' : hoFunctor.obj (sHom (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).toSSet Corner)}
      (u : (hoEHomMap _ cornerToCochains).obj z ⟶ (hoEHomMap _ cornerToCochains).obj z')
      (v : (hoEHomMap _ cornerToPoint).obj z ⟶ (hoEHomMap _ cornerToPoint).obj z'),
      Arrow.mk ((hoEHomMap _ coboundaryMap).map u) = Arrow.mk ((hoEHomMap _ zeroPoint).map v) →
      ∃ w : z ⟶ z', (hoEHomMap _ cornerToCochains).map w = u ∧
        (hoEHomMap _ cornerToPoint).map w = v := by
  intro hfull
  let A := (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).toSSet
  let φ : A ⟶ Corner := cocycleSpace.lift _ coboundary_faceCochain
  let φ₀ : A ⟶ Corner := cocycleSpace.lift 0 coboundary_zero
  let z : hoFunctor.obj (sHom A Corner) := HomotopyCategory.mk (vertex φ)
  let z' : hoFunctor.obj (sHom A Corner) := HomotopyCategory.mk (vertex φ₀)
  obtain ⟨hu⟩ := nonempty_unique_hom_cochains _ A ((hoEHomMap A cornerToCochains).obj z)
    ((hoEHomMap A cornerToCochains).obj z')
  obtain ⟨hv⟩ := nonempty_unique_hom_point A ((hoEHomMap A cornerToPoint).obj z)
    ((hoEHomMap A cornerToPoint).obj z')
  have hsq : hoEHomMap A cornerToCochains ⋙ hoEHomMap A coboundaryMap =
      hoEHomMap A cornerToPoint ⋙ hoEHomMap A zeroPoint := by
    simp only [hoEHomMap, ← Cat.Hom.comp_toFunctor, ← Functor.map_comp, ← eHomWhiskerLeft_comp,
      isPullback_square.w]
  obtain ⟨hB⟩ := nonempty_unique_hom_cochains (fun _ => 3) A
    ((hoEHomMap A coboundaryMap).obj ((hoEHomMap A cornerToCochains).obj z))
    ((hoEHomMap A coboundaryMap).obj ((hoEHomMap A cornerToCochains).obj z'))
  obtain ⟨w, -, -⟩ := hfull hu.default hv.default ((Arrow.mk_eq_mk_iff _ _).2
    ⟨Functor.congr_obj hsq z, Functor.congr_obj hsq z',
      (hB.uniq _).trans (hB.uniq _).symm⟩)
  have h := eq_of_hom (fun x => (QuotientAddGroup.mk (vertexCochain x) : Classes A))
    (fun e => class_eq_of_edge e) w
  rw [vertexCochain_vertex, vertexCochain_vertex, cocycleSpace.pullCochain_lift,
    cocycleSpace.pullCochain_lift] at h
  obtain ⟨e, he⟩ := QuotientAddGroup.eq.1 h
  refine not_coboundary_faceCochain (-e) ?_
  rw [← coboundaryHom_apply, map_neg, he, add_zero, neg_neg]

/-- The comparison functor of the square is bijective on objects at every simplicial set. -/
theorem existsUnique_obj (A : SSet.{0}) (x : hoFunctor.obj (sHom A TwoCochains))
    (y : hoFunctor.obj (sHom A (Δ[0] : SSet.{0})))
    (hxy : (hoEHomMap A coboundaryMap).obj x = (hoEHomMap A zeroPoint).obj y) :
    ∃! z, (hoEHomMap A cornerToCochains).obj z = x ∧ (hoEHomMap A cornerToPoint).obj z = y := by
  obtain ⟨a, rfl⟩ := x.mk_surjective
  obtain ⟨b, rfl⟩ := y.mk_surjective
  have sq : IsPullback (eHomWhiskerLeft SSet A cornerToCochains)
      (eHomWhiskerLeft SSet A cornerToPoint) (eHomWhiskerLeft SSet A coboundaryMap)
      (eHomWhiskerLeft SSet A zeroPoint) := isPullback_square.map (ihom A)
  have hab : (eHomWhiskerLeft SSet A coboundaryMap).app _ a =
      (eHomWhiskerLeft SSet A zeroPoint).app _ b :=
    congrArg (fun t : ((truncation 2).obj (sHom A ThreeCochains)).HomotopyCategory => t.as.as) hxy
  obtain ⟨c, hc₁, hc₂⟩ := InfinityCat.exists_app_of_isPullback sq a b hab
  refine ⟨HomotopyCategory.mk c, ⟨congrArg
    (fun t => HomotopyCategory.mk (V := (truncation 2).obj (sHom A TwoCochains)) t) hc₁, congrArg
    (fun t => HomotopyCategory.mk (V := (truncation 2).obj (sHom A (Δ[0] : SSet.{0}))) t) hc₂⟩,
    fun z' hz' => ?_⟩
  obtain ⟨c', rfl⟩ := z'.mk_surjective
  refine congrArg HomotopyCategory.mk
    (InfinityCat.app_ext_of_isPullback sq (Eq.trans ?_ hc₁.symm) (Eq.trans ?_ hc₂.symm))
  · exact congrArg
      (fun t : ((truncation 2).obj (sHom A TwoCochains)).HomotopyCategory => t.as.as) hz'.1
  · exact congrArg
      (fun t : ((truncation 2).obj (sHom A (Δ[0] : SSet.{0}))).HomotopyCategory => t.as.as) hz'.2

end FoundationalLemmas.FullAtPoint
