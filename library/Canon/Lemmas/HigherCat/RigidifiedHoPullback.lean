import Canon.Lemmas.HigherCat.FullSubcomplexLoops
import Canon.Lemmas.HigherCat.HoPullbackHomotopy

/-!
# Rigidified homotopy fibre products

Let a map `φ` of homotopy fibre products lie along a homotopy over maps `a`, `b` and `c`, let `e`
be a retraction of `a` and `t` a map whose values lie in the component of a point `x`. If `a`,
`b` and `c` are weak equivalences on the loops at `x` and the points that matter lie in its
component, then `φ` is a weak equivalence after rigidifying along `t`: only the components of `x`
and of its images occur.

## Main results

* `HigherCat.exists_lift_map_fullSubcomplex`: lifting to homotopy fibre products of components.
* `HigherCat.isWeakEquivalence_rigidified`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open InfinityCat
open SSet (ι₀ ι₁)

noncomputable section

namespace HigherCat

variable {A B K W V V' X U T : SSet.{u}}

/-- The vertices of a cylinder with ends in a set lie in it. -/
theorem mem_of_cylinder_ends {S : Set (X _⦋0⦌)} (q : K ⊗ Δ[1] ⟶ X)
    (h₀ : ∀ k, (ι₀ ≫ q).app _ k ∈ S) (h₁ : ∀ k, (ι₁ ≫ q).app _ k ∈ S) :
    ∀ v, q.app _ v ∈ S := by
  rintro ⟨k, v⟩
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  match i with
  | 0 => exact h₀ k
  | 1 => exact h₁ k

/-- The vertices of the components of a point and of its image. -/
abbrev component (x : Δ[0] ⟶ X) : Set (X _⦋0⦌) :=
  {v | SSet.π₀.mk v = SSet.π₀.mk (SSet.yonedaEquiv x)}

/-- A map takes components to components. -/
theorem app_mem_component (f : W ⟶ X) (x : Δ[0] ⟶ W) :
    ∀ v ∈ component x, f.app _ v ∈ component (x ≫ f) := fun v hv ↦ by
  change SSet.π₀.mk _ = SSet.π₀.mk _
  rw [SSet.yonedaEquiv_comp, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
  exact congrArg _ hv

/-- A map restricted to a component. -/
abbrev componentRestrict (f : W ⟶ X) (x : Δ[0] ⟶ W) :
    (fullSubcomplex W (component x) : SSet.{u}) ⟶ fullSubcomplex X (component (x ≫ f)) :=
  restrictFull f (app_mem_component f x)

/-- The component of a point is connected. -/
theorem subsingleton_π₀_component [SSet.KanComplex W] (x : Δ[0] ⟶ W) :
    Subsingleton (SSet.π₀ (fullSubcomplex W (component x) : SSet.{u})) := by
  refine ⟨fun v w ↦ ?_⟩
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective v
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective w
  have hv : v.1 ∈ component x := (vertex_mem_fullSubcomplex_iff _).1 v.2
  have hw : w.1 ∈ component x := (vertex_mem_fullSubcomplex_iff _).1 w.2
  exact π₀_mk_eq_of_fullSubcomplex (hv.trans hw.symm)

/-- A weak equivalence on the loops at a point is one on its component. -/
theorem isWeakEquivalence_componentRestrict [SSet.KanComplex W] [SSet.KanComplex X] (f : W ⟶ X)
    (x : Δ[0] ⟶ W) (h : IsWeakEquivalence (pathsMap f x x)) :
    IsWeakEquivalence (componentRestrict f x) := by
  refine isWeakEquivalence_restrictFull f _ (fun v hv w hw _ ↦ hv.trans hw.symm)
    (fun v hv ↦ ⟨SSet.yonedaEquiv x, rfl, ?_⟩) fun v hv ↦
      (isWeakEquivalence_pathsMap_self_iff f (by rw [SSet.yonedaEquiv_const]; exact hv.symm)).1 h
  rw [← SSet.yonedaEquiv_comp]
  exact hv.symm

/-- The homotopy fibre product of components maps monomorphically to the whole one. -/
theorem mono_map_fullSubcomplex {f : A ⟶ X} {g : B ⟶ X} {SA : Set (A _⦋0⦌)} {SB : Set (B _⦋0⦌)}
    {SX : Set (X _⦋0⦌)} {f' : (fullSubcomplex A SA : SSet.{u}) ⟶ fullSubcomplex X SX}
    {g' : (fullSubcomplex B SB : SSet.{u}) ⟶ fullSubcomplex X SX}
    (hf : f' ≫ (fullSubcomplex X SX).ι = (fullSubcomplex A SA).ι ≫ f)
    (hg : g' ≫ (fullSubcomplex X SX).ι = (fullSubcomplex B SB).ι ≫ g) :
    Mono (hoPullback.map (fullSubcomplex A SA).ι (fullSubcomplex B SB).ι (fullSubcomplex X SX).ι
      hf hg) := by
  refine ⟨fun {K} u v h ↦ hoPullback.hom_ext ?_ ?_ (uncurry_injective ?_)⟩
  · rw [← cancel_mono (fullSubcomplex A SA).ι]
    simpa using congrArg (· ≫ hoPullback.fst f g) h
  · rw [← cancel_mono (fullSubcomplex B SB).ι]
    simpa using congrArg (· ≫ hoPullback.snd f g) h
  · rw [← cancel_mono (fullSubcomplex X SX).ι, ← uncurry_natural_right, ← uncurry_natural_right]
    refine congrArg _ ?_
    simpa [hoPullback.map_path] using congrArg (· ≫ hoPullback.path f g) h

/-- A family of paths with ends in chosen vertices lifts to theirs. -/
theorem exists_lift_pathSpace {S : Set (X _⦋0⦌)} (r : K ⟶ pathSpace X)
    (h : ∀ i k, (r ≫ pathSpace.ev X i).app _ k ∈ S) :
    ∃ r', r' ≫ (ihom Δ[1]).map (fullSubcomplex X S).ι = r := by
  let q : K ⊗ Δ[1] ⟶ X := (β_ _ _).hom ≫ uncurry r
  have hq : ∀ v, q.app _ v ∈ S := mem_of_cylinder_ends q
    (fun k ↦ by
      rw [← Category.assoc, show ι₀ ≫ (β_ K Δ[1]).hom = pathSpace.incl K 0 from
        CartesianMonoidalCategory.hom_ext _ _ rfl rfl, ← pathSpace.comp_ev]
      exact h 0 k)
    (fun k ↦ by
      rw [← Category.assoc, show ι₁ ≫ (β_ K Δ[1]).hom = pathSpace.incl K 1 from
        CartesianMonoidalCategory.hom_ext _ _ rfl rfl, ← pathSpace.comp_ev]
      exact h 1 k)
  refine ⟨curry ((β_ _ _).hom ≫ liftFull q hq), uncurry_injective ?_⟩
  rw [uncurry_natural_right, uncurry_curry, Category.assoc, SSet.Subcomplex.lift_ι,
    SymmetricCategory.symmetry_assoc]

/-- Families of paths in chosen vertices are determined by those in the whole. -/
theorem pathSpace_map_ι_injective {S : Set (X _⦋0⦌)} {r r' : K ⟶ pathSpace (fullSubcomplex X S)}
    (h : r ≫ (ihom Δ[1]).map (fullSubcomplex X S).ι = r' ≫ (ihom Δ[1]).map (fullSubcomplex X S).ι) :
    r = r' := by
  refine uncurry_injective ?_
  rw [← cancel_mono (fullSubcomplex X S).ι, ← uncurry_natural_right, ← uncurry_natural_right, h]

/-- A map to a homotopy fibre product with legs in chosen vertices lifts to theirs. -/
theorem exists_lift_map_fullSubcomplex {f : A ⟶ X} {g : B ⟶ X} {SA : Set (A _⦋0⦌)}
    {SB : Set (B _⦋0⦌)} {SX : Set (X _⦋0⦌)}
    {f' : (fullSubcomplex A SA : SSet.{u}) ⟶ fullSubcomplex X SX}
    {g' : (fullSubcomplex B SB : SSet.{u}) ⟶ fullSubcomplex X SX}
    (hf : f' ≫ (fullSubcomplex X SX).ι = (fullSubcomplex A SA).ι ≫ f)
    (hg : g' ≫ (fullSubcomplex X SX).ι = (fullSubcomplex B SB).ι ≫ g) (r : K ⟶ hoPullback f g)
    (hA : ∀ k, (r ≫ hoPullback.fst f g).app _ k ∈ SA)
    (hB : ∀ k, (r ≫ hoPullback.snd f g).app _ k ∈ SB) :
    ∃ r', r' ≫ hoPullback.map (fullSubcomplex A SA).ι (fullSubcomplex B SB).ι
      (fullSubcomplex X SX).ι hf hg = r := by
  let a := liftFull (S := SA) (r ≫ hoPullback.fst f g) hA
  let b := liftFull (S := SB) (r ≫ hoPullback.snd f g) hB
  have h₀ : (r ≫ hoPullback.path f g) ≫ pathSpace.ev X 0 =
      a ≫ f' ≫ (fullSubcomplex X SX).ι := by
    rw [hf, ← Category.assoc a, SSet.Subcomplex.lift_ι, Category.assoc, Category.assoc,
      hoPullback.condition₀]
  have h₁ : (r ≫ hoPullback.path f g) ≫ pathSpace.ev X 1 =
      b ≫ g' ≫ (fullSubcomplex X SX).ι := by
    rw [hg, ← Category.assoc b, SSet.Subcomplex.lift_ι, Category.assoc, Category.assoc,
      hoPullback.condition₁]
  obtain ⟨p, hp⟩ := exists_lift_pathSpace (S := SX) (r ≫ hoPullback.path f g) fun i k ↦
    match i with
    | 0 => by rw [h₀]; exact (vertex_mem_fullSubcomplex_iff _).1 ((a ≫ f').app _ k).2
    | 1 => by rw [h₁]; exact (vertex_mem_fullSubcomplex_iff _).1 ((b ≫ g').app _ k).2
  have hpi : ∀ i, (p ≫ pathSpace.ev _ i) ≫ (fullSubcomplex X SX).ι =
      r ≫ hoPullback.path f g ≫ pathSpace.ev X i := fun i ↦ by
    rw [Category.assoc, ← pathSpace.map_ev, ← Category.assoc, hp, Category.assoc]
  refine ⟨hoPullback.mk a b p ?_ ?_, hoPullback.hom_ext ?_ ?_ ?_⟩
  · rw [← cancel_mono (fullSubcomplex X SX).ι, hpi, ← hoPullback.condition₀, Category.assoc, hf,
      ← Category.assoc a, SSet.Subcomplex.lift_ι, Category.assoc]
  · rw [← cancel_mono (fullSubcomplex X SX).ι, hpi, ← hoPullback.condition₁, Category.assoc, hg,
      ← Category.assoc b, SSet.Subcomplex.lift_ι, Category.assoc]
  · simp [a]
  · simp [b]
  · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, hp]

/-- A base change of a monomorphism that reaches all points is an isomorphism. -/
theorem isIso_map_left {t : T ⟶ W} {p : A ⟶ W} (j : B ⟶ A) [Mono j]
    (h : ∃ r, r ≫ j = hoPullback.fst p t) :
    IsIso (hoPullback.map (f := j ≫ p) (g := t) (f' := p) (g' := t) j (𝟙 _) (𝟙 _) (by simp)
      (by simp)) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨hoPullback.mk r (hoPullback.snd p t) (hoPullback.path p t)
    (by rw [← Category.assoc, hr, hoPullback.condition₀]) (hoPullback.condition₁ p t), ?_, ?_⟩
  · refine hoPullback.hom_ext ?_ (by simp) (by simp [hoPullback.map_path])
    rw [← cancel_mono j]
    simp [hr]
  · exact hoPullback.hom_ext (by simp [hr]) (by simp) (by simp [hoPullback.map_path])

/-- The two legs of a point of a homotopy fibre product are in one component. -/
theorem π₀_mk_fst_eq_snd (f : A ⟶ X) (g : B ⟶ X) (v : (hoPullback f g) _⦋0⦌) :
    SSet.π₀.mk ((hoPullback.fst f g ≫ f).app _ v) =
      SSet.π₀.mk ((hoPullback.snd f g ≫ g).app _ v) := by
  obtain ⟨r, rfl⟩ : ∃ r : Δ[0] ⟶ hoPullback f g, SSet.yonedaEquiv r = v :=
    ⟨_, SSet.yonedaEquiv.apply_symm_apply v⟩
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  obtain ⟨ε⟩ := (pathSpace.exists_hom_iff_nonempty_edge
    (SSet.yonedaEquiv (r ≫ hoPullback.fst f g ≫ f))
    (SSet.yonedaEquiv (r ≫ hoPullback.snd f g ≫ g))).1
    ⟨r ≫ hoPullback.path f g,
      by rw [const_yonedaEquiv, Category.assoc, hoPullback.condition₀],
      by rw [const_yonedaEquiv, Category.assoc, hoPullback.condition₁]⟩
  exact SSet.π₀.sound ε

variable [SSet.KanComplex W] [SSet.KanComplex V] [SSet.KanComplex V'] [SSet.KanComplex X]
  [SSet.KanComplex U] [SSet.KanComplex T]

/-- **A map along a homotopy is a weak equivalence after rigidifying.** -/
theorem isWeakEquivalence_rigidified {z : W ⟶ V} {c : V ⟶ V'} {f : X ⟶ V'} {g : U ⟶ V'}
    {a : W ⟶ X} {b : W ⟶ U} {e : X ⟶ W} (t : T ⟶ W) (x : Δ[0] ⟶ W)
    (hc : IsWeakEquivalence (pathsMap c (x ≫ z) (x ≫ z)))
    (ha : IsWeakEquivalence (pathsMap a x x)) (hb : IsWeakEquivalence (pathsMap b x x))
    (ht : ∀ v, t.app _ v ∈ component x)
    (hz : ∀ v, z.app _ v ∈ component (x ≫ z) → v ∈ component x)
    (hfg : ∀ v : (hoPullback f g) _⦋0⦌, (hoPullback.fst f g ≫ e).app _ v ∈ component x →
      (hoPullback.fst f g).app _ v ∈ component (x ≫ a) ∧
        (hoPullback.snd f g).app _ v ∈ component (x ≫ b))
    {H : W ⊗ Δ[1] ⟶ V'} (h₀ : ι₀ ≫ H = z ≫ c) (h₁ : ι₁ ≫ H = a ≫ f) (h₁' : ι₁ ≫ H = b ≫ g)
    {L : hoPullback z z ⊗ Δ[1] ⟶ pathSpace V'}
    (hL₀ : L ≫ pathSpace.ev V' 0 = hoPullback.fst z z ▷ Δ[1] ≫ H)
    (hL₁ : L ≫ pathSpace.ev V' 1 = hoPullback.snd z z ▷ Δ[1] ≫ H)
    (hι₀ : ι₀ ≫ L = hoPullback.path z z ≫ (ihom Δ[1]).map c)
    (φ : hoPullback z z ⟶ hoPullback f g) (hι₁ : ι₁ ≫ L = φ ≫ hoPullback.path f g)
    (hφ₁ : φ ≫ hoPullback.fst f g = hoPullback.fst z z ≫ a)
    (hφ₂ : φ ≫ hoPullback.snd f g = hoPullback.snd z z ≫ b)
    (hφ : hoPullback.fst z z = φ ≫ hoPullback.fst f g ≫ e) :
    IsWeakEquivalence (hoPullback.map (f := hoPullback.fst z z) (g := t)
      (f' := hoPullback.fst f g ≫ e) (g' := t) φ (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hφ) (by simp)) := by
  -- the components
  have eq₁ : component (x ≫ a ≫ f) = component (x ≫ b ≫ g) := by rw [← h₁, ← h₁']
  let SW := component x
  let SV' := component (x ≫ a ≫ f)
  let z' := componentRestrict z x
  have mH : ∀ v ∈ component (x ≫ z), c.app _ v ∈ SV' := fun v hv ↦ by
    have h := app_mem_component c (x ≫ z) v hv
    have hp : ∀ (i : Fin 2) (ι : W ⟶ W ⊗ Δ[1]), pathSpace.incl W i ≫ (β_ _ _).hom = ι →
        (x ≫ curry ((β_ _ _).hom ≫ H)) ≫ pathSpace.ev V' i =
          SSet.const (SSet.yonedaEquiv (x ≫ ι ≫ H)) := fun i ι e ↦ by
      rw [Category.assoc, pathSpace.comp_ev, uncurry_curry, reassoc_of% e, const_yonedaEquiv]
    have : SSet.π₀.mk (SSet.yonedaEquiv ((x ≫ z) ≫ c)) =
        SSet.π₀.mk (SSet.yonedaEquiv (x ≫ a ≫ f)) := by
      rw [Category.assoc, ← h₀, ← h₁]
      obtain ⟨ε⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1
        ⟨_, hp 0 ι₀ (CartesianMonoidalCategory.hom_ext _ _ rfl rfl),
          hp 1 ι₁ (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)⟩
      exact SSet.π₀.sound ε
    exact h.trans this
  let c' : (fullSubcomplex V (component (x ≫ z)) : SSet.{u}) ⟶ fullSubcomplex V' SV' :=
    restrictFull c mH
  let a' := componentRestrict a x
  let b' := componentRestrict b x
  let f' : (fullSubcomplex X (component (x ≫ a)) : SSet.{u}) ⟶ fullSubcomplex V' SV' :=
    restrictFull f fun v hv ↦ by
      have := app_mem_component f (x ≫ a) v hv
      rwa [Category.assoc] at this
  let g' : (fullSubcomplex U (component (x ≫ b)) : SSet.{u}) ⟶ fullSubcomplex V' SV' :=
    restrictFull g fun v hv ↦ by
      have := app_mem_component g (x ≫ b) v hv
      rwa [Category.assoc, ← eq₁] at this
  have := kanComplex_fullSubcomplex (X := W) SW
  have := kanComplex_fullSubcomplex (X := V) (component (x ≫ z))
  have := kanComplex_fullSubcomplex (X := V') SV'
  have := kanComplex_fullSubcomplex (X := X) (component (x ≫ a))
  have := kanComplex_fullSubcomplex (X := U) (component (x ≫ b))
  have hc' : IsWeakEquivalence c' := by
    refine isWeakEquivalence_restrictFull c _ (fun v hv w hw _ ↦ hv.trans hw.symm)
      (fun v hv ↦ ⟨SSet.yonedaEquiv (x ≫ z), rfl, (mH _ rfl).trans hv.symm⟩) fun v hv ↦
        (isWeakEquivalence_pathsMap_self_iff c ?_).1 hc
    rw [SSet.yonedaEquiv_const]
    exact hv.symm
  have ha' := isWeakEquivalence_componentRestrict a x ha
  have hb' := isWeakEquivalence_componentRestrict b x hb
  -- the homotopy and the paths on the components
  have memW : ∀ k : (fullSubcomplex W SW : SSet.{u}) _⦋0⦌, k.1 ∈ SW := fun k ↦
    (vertex_mem_fullSubcomplex_iff _).1 k.2
  let H' : (fullSubcomplex W SW : SSet.{u}) ⊗ Δ[1] ⟶ fullSubcomplex V' SV' :=
    liftFull ((fullSubcomplex W SW).ι ▷ Δ[1] ≫ H) (mem_of_cylinder_ends _
      (fun k ↦ by
        rw [SSet.ι₀_comp_assoc, h₀]
        exact mH _ (app_mem_component z x _ (memW k)))
      fun k ↦ by
        rw [SSet.ι₁_comp_assoc, h₁]
        have := app_mem_component (a ≫ f) x _ (memW k)
        exact this)
  have hH : H' ≫ (fullSubcomplex V' SV').ι = (fullSubcomplex W SW).ι ▷ Δ[1] ≫ H :=
    SSet.Subcomplex.lift_ι _ _
  let I := hoPullback.map (f := z') (g := z') (f' := z) (g' := z) (fullSubcomplex W SW).ι
    (fullSubcomplex W SW).ι (fullSubcomplex V (component (x ≫ z))).ι
    (restrictFull_ι _ _) (restrictFull_ι _ _)
  let J := hoPullback.map (f := f') (g := g') (f' := f) (g' := g)
    (fullSubcomplex X (component (x ≫ a))).ι (fullSubcomplex U (component (x ≫ b))).ι
    (fullSubcomplex V' SV').ι (restrictFull_ι _ _) (restrictFull_ι _ _)
  have hIL : ∀ (i : Fin 2) (leg : hoPullback z' z' ⟶ fullSubcomplex W SW) (r : hoPullback z z ⟶ W),
      L ≫ pathSpace.ev V' i = r ▷ Δ[1] ≫ H → leg ≫ (fullSubcomplex W SW).ι = I ≫ r →
        (I ▷ Δ[1] ≫ L) ≫ pathSpace.ev V' i =
          (leg ▷ Δ[1] ≫ H') ≫ (fullSubcomplex V' SV').ι := fun i leg r hr hl ↦ by
    rw [Category.assoc, hr, ← comp_whiskerRight_assoc, ← hl, comp_whiskerRight_assoc,
      Category.assoc, hH]
  have hfI : hoPullback.fst z' z' ≫ (fullSubcomplex W SW).ι = I ≫ hoPullback.fst z z :=
    (hoPullback.map_fst _ _ _ _ _).symm
  have hsI : hoPullback.snd z' z' ≫ (fullSubcomplex W SW).ι = I ≫ hoPullback.snd z z :=
    (hoPullback.map_snd _ _ _ _ _).symm
  obtain ⟨L', hL'⟩ := exists_lift_pathSpace (S := SV') (I ▷ Δ[1] ≫ L) fun i k ↦
    match i with
    | 0 => by
      rw [hIL 0 _ _ hL₀ hfI]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((_ ≫ H').app _ k).2
    | 1 => by
      rw [hIL 1 _ _ hL₁ hsI]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((_ ≫ H').app _ k).2
  obtain ⟨φ', hφ'⟩ := exists_lift_map_fullSubcomplex (f' := f') (g' := g')
    (restrictFull_ι _ _) (restrictFull_ι _ _) (I ≫ φ)
    (fun k ↦ by
      rw [Category.assoc, hφ₁, ← reassoc_of% hfI]
      exact app_mem_component a x _ (memW _))
    (fun k ↦ by
      rw [Category.assoc, hφ₂, ← reassoc_of% hsI]
      exact app_mem_component b x _ (memW _))
  have hJ₁ : φ' ≫ hoPullback.fst f' g' = hoPullback.fst z' z' ≫ a' := by
    rw [← cancel_mono (fullSubcomplex X (component (x ≫ a))).ι, Category.assoc, Category.assoc,
      ← hoPullback.map_fst (f' := f) (g' := g) _ _ _ (restrictFull_ι _ _) (restrictFull_ι _ _),
      reassoc_of% hφ', hφ₁, restrictFull_ι, ← reassoc_of% hfI]
  have hJ₂ : φ' ≫ hoPullback.snd f' g' = hoPullback.snd z' z' ≫ b' := by
    rw [← cancel_mono (fullSubcomplex U (component (x ≫ b))).ι, Category.assoc, Category.assoc,
      ← hoPullback.map_snd (f' := f) (g' := g) _ _ _ (restrictFull_ι _ _) (restrictFull_ι _ _),
      reassoc_of% hφ', hφ₂, restrictFull_ι, ← reassoc_of% hsI]
  have hw : IsWeakEquivalence φ' := by
    refine isWeakEquivalence_of_hoPullback_homotopy (c := c') hc' ha' hb' (H := H') (L := L')
      ?_ ?_ ?_ ?_ ?_ ?_ φ' ?_ hJ₁ hJ₂
    · rw [← cancel_mono (fullSubcomplex V' SV').ι, Category.assoc, hH, SSet.ι₀_comp_assoc, h₀]
      simp [z', c', SW]
    · rw [← cancel_mono (fullSubcomplex V' SV').ι, Category.assoc, hH, SSet.ι₁_comp_assoc, h₁]
      simp [f', SW]
    · rw [← cancel_mono (fullSubcomplex V' SV').ι, Category.assoc, hH, SSet.ι₁_comp_assoc, h₁']
      simp [g', SW]
    · rw [← cancel_mono (fullSubcomplex V' SV').ι, Category.assoc, ← pathSpace.map_ev,
        reassoc_of% hL', ← hIL 0 _ _ hL₀ hfI, Category.assoc]
    · rw [← cancel_mono (fullSubcomplex V' SV').ι, Category.assoc, ← pathSpace.map_ev,
        reassoc_of% hL', ← hIL 1 _ _ hL₁ hsI, Category.assoc]
    · refine pathSpace_map_ι_injective ?_
      rw [Category.assoc, hL', SSet.ι₀_comp_assoc, hι₀, hoPullback.map_path_assoc]
      simp [c', ← Functor.map_comp]
    · refine pathSpace_map_ι_injective ?_
      rw [Category.assoc, hL', SSet.ι₁_comp_assoc, hι₁, ← reassoc_of% hφ', hoPullback.map_path,
        Category.assoc]
  -- all points of the rigidified products lie over the components
  let p := hoPullback.fst z z
  let q := hoPullback.fst f g ≫ e
  have : Mono I := mono_map_fullSubcomplex _ _
  have : Mono J := mono_map_fullSubcomplex _ _
  have hI : ∃ r, r ≫ I = hoPullback.fst p t := by
    have h : ∀ k, (hoPullback.fst p t ≫ hoPullback.fst z z).app _ k ∈ SW := fun k ↦
      (π₀_mk_fst_eq_snd p t k).trans (ht _)
    refine exists_lift_map_fullSubcomplex _ _ _ h fun k ↦ hz _ ?_
    exact (π₀_mk_fst_eq_snd z z ((hoPullback.fst p t).app _ k)).symm.trans
      (app_mem_component z x _ (h k))
  have hJ : ∃ r, r ≫ J = hoPullback.fst q t :=
    exists_lift_map_fullSubcomplex _ _ _
      (fun k ↦ (hfg _ ((π₀_mk_fst_eq_snd q t k).trans (ht _))).1)
      fun k ↦ (hfg _ ((π₀_mk_fst_eq_snd q t k).trans (ht _))).2
  have := isIso_map_left (p := p) (t := t) I hI
  have := isIso_map_left (p := q) (t := t) J hJ
  have := kanComplex_hoPullback z z
  have := kanComplex_hoPullback f g
  have := kanComplex_hoPullback z' z'
  have := kanComplex_hoPullback f' g'
  let M : hoPullback (I ≫ p) t ⟶ hoPullback (J ≫ q) t := hoPullback.map φ' (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, reassoc_of% hφ']; exact congrArg (I ≫ ·) hφ) (by simp)
  have hM : IsWeakEquivalence M := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hw
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) _ _
  refine (isWeakEquivalence_of_isIso (hoPullback.map (f := I ≫ p) (g := t) (f' := p) (g' := t)
    I (𝟙 _) (𝟙 _) _ _)).of_comp_left ?_
  have := hM.comp (isWeakEquivalence_of_isIso (hoPullback.map (f := J ≫ q) (g := t) (f' := q)
    (g' := t) J (𝟙 _) (𝟙 _) _ _))
  refine (congrArg IsWeakEquivalence ?_).mp this
  refine hoPullback.hom_ext ?_ (by simp [M, p, q]) (by simp [M, p, q, hoPullback.map_path])
  simp [M, p, q, J, hφ']

end HigherCat

end
