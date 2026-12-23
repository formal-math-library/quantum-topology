import Canon.Lemmas.HigherCat.LoopingComponentwise
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Replacements of componentwise inclusions

Along a levelwise weak equivalence into Kan complexes, a full componentwise inclusion is replaced
by the inclusion of the path components that it meets: a full componentwise inclusion of Kan
complexes, to whose source the original one maps by a levelwise weak equivalence.

## Main definitions and results

* `HigherCat.isComponentwiseMono_componentsSubcomplex`: a union of path components is one of
  components, and Kan when the space is (`HigherCat.kanComplex_componentsSubcomplex`).
* `HigherCat.exists_componentwise_replacement`
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

variable {A B : SSet.{u}}

/-- The union of the path components in `S`: the simplices whose vertices all lie in them. -/
def componentsSubcomplex (X : SSet.{u}) (S : Set (SSet.π₀ X)) : X.Subcomplex where
  obj L := {x | ∀ i : Fin (L.unop.len + 1), SSet.π₀.mk (vertex (n := L.unop) x i) ∈ S}
  map {L L'} θ x hx i := by
    have h := hx (θ.unop.toOrderHom i)
    rw [← vertex_map θ.unop] at h
    exact h

/-- A vertex lies in the union exactly when its component is one of those given. -/
theorem mem_componentsSubcomplex_zero {S : Set (SSet.π₀ B)} {b : B _⦋0⦌} :
    b ∈ (componentsSubcomplex _ S).obj (op ⦋0⦌) ↔ SSet.π₀.mk b ∈ S := by
  have h : ∀ i : Fin 1, vertex (n := ⦋0⦌) b i = b := fun i => by
    rw [vertex, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ i) (𝟙 _), op_id]
    exact ConcreteCategory.congr_hom (B.map_id _) b
  refine ⟨fun hb => by simpa [h] using hb 0, fun hb i => ?_⟩
  show SSet.π₀.mk (vertex (n := ⦋0⦌) b i) ∈ S
  rwa [h]

/-- A simplex lies in the union as soon as one of its vertices does. -/
theorem mem_componentsSubcomplex_of_vertex {S : Set (SSet.π₀ B)} {L : SimplexCategory}
    {s : B.obj (op L)} (i : Fin (L.len + 1)) (h : SSet.π₀.mk (vertex s i) ∈ S) :
    s ∈ (componentsSubcomplex _ S).obj (op L) :=
  fun j => (π₀_mk_vertex_eq s i j) ▸ h

/-- A union of path components is included componentwise. -/
theorem isComponentwiseMono_componentsSubcomplex (S : Set (SSet.π₀ B)) :
    IsComponentwiseMono (componentsSubcomplex _ S).ι := by
  refine ⟨fun L _ _ h => Subtype.ext h, fun L s v h => ?_⟩
  obtain ⟨⟨b, hb⟩, rfl⟩ := h
  refine ⟨⟨s, mem_componentsSubcomplex_of_vertex (v.toOrderHom 0) ?_⟩, rfl⟩
  rw [vertex, ← SimplexCategory.eq_const_of_zero v]
  exact mem_componentsSubcomplex_zero.1 hb

/-- A union of path components of a Kan complex is a Kan complex. -/
theorem kanComplex_componentsSubcomplex [SSet.KanComplex B] (S : Set (SSet.π₀ B)) :
    SSet.KanComplex (componentsSubcomplex _ S : SSet.{u}) := by
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
  intro X Y j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  constructor
  intro f g sq
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (f ≫ (componentsSubcomplex _ S).ι)
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨l, hl⟩ := (isComponentwiseMono_componentsSubcomplex S).exists_lift σ fun w => by
    have h₁ : SSet.π₀.mk (σ.app (op ⦋0⦌) w) =
        SSet.π₀.mk (σ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm
          ((SimplexCategory.δ j).toOrderHom 0))) := by
      rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
      exact congrArg _ (Subsingleton.elim _ _)
    refine ⟨⟨_, mem_componentsSubcomplex_zero.2 (h₁ ▸ ?_)⟩, rfl⟩
    have e : SSet.stdSimplex.δ j ≫ σ =
        (SSet.horn.ι i j hj ≫ f) ≫ (componentsSubcomplex _ S).ι := by
      rw [Category.assoc, hσ, ← Category.assoc, SSet.horn.ι_ι]
    have e' := congrArg (fun ψ => ψ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) e
    have hj' : (SSet.stdSimplex.δ j).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
        SSet.stdSimplex.obj₀Equiv.symm ((SimplexCategory.δ j).toOrderHom 0) :=
      SSet.stdSimplex.objEquiv.injective (by ext q; fin_cases q; rfl)
    rw [← hj']
    exact e' ▸ mem_componentsSubcomplex_zero.1 ((SSet.horn.ι i j hj ≫ f).app (op ⦋0⦌) _).2
  exact ⟨⟨{ l := l
            fac_left := by
              rw [← cancel_mono (componentsSubcomplex _ S).ι, Category.assoc, hl, hσ]
            fac_right := by apply Limits.IsTerminal.hom_ext Limits.terminalIsTerminal }⟩⟩

variable {f : A ⟶ B}

/-- The image of a componentwise inclusion is a union of path components. -/
theorem IsComponentwiseMono.mem_range_of_π₀_mk_eq (hf : IsComponentwiseMono f) {a b : B _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) :
    a ∈ Set.range (f.app (op ⦋0⦌)) ↔ b ∈ Set.range (f.app (op ⦋0⦌)) := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    have key : ∀ i j : Fin 2, vertex (n := ⦋1⦌) e.edge i ∈ Set.range (f.app (op ⦋0⦌)) →
        vertex (n := ⦋1⦌) e.edge j ∈ Set.range (f.app (op ⦋0⦌)) := fun i j hi => by
      obtain ⟨t, ht⟩ := hf.2 ⦋1⦌ e.edge _ hi
      exact ⟨vertex t j, (NatTrans.naturality_apply f _ t).trans (congrArg (vertex · j) ht)⟩
    have h₀ : vertex (n := ⦋1⦌) e.edge 0 = a := by
      rw [vertex, ← SimplexCategory.δ_one_eq_const]; exact e.src_eq
    have h₁ : vertex (n := ⦋1⦌) e.edge 1 = b := by
      rw [vertex, ← SimplexCategory.δ_zero_eq_const]; exact e.tgt_eq
    exact ⟨fun h => (congrArg (· ∈ Set.range _) h₁).mp
        (key 0 1 ((congrArg (· ∈ Set.range _) h₀).mpr h)),
      fun h => (congrArg (· ∈ Set.range _) h₀).mp
        (key 1 0 ((congrArg (· ∈ Set.range _) h₁).mpr h))⟩
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Membership in the image of a componentwise inclusion is decided at any vertex. -/
theorem IsComponentwiseMono.mem_range_iff (hf : IsComponentwiseMono f) {L : SimplexCategory}
    (s : B.obj (op L)) (i : Fin (L.len + 1)) :
    s ∈ Set.range (f.app (op L)) ↔ vertex s i ∈ Set.range (f.app (op ⦋0⦌)) :=
  ⟨fun ⟨t, ht⟩ => ⟨vertex t i,
    (NatTrans.naturality_apply f _ t).trans (congrArg (vertex · i) ht)⟩, hf.2 L s _⟩

open Classical in
/-- A componentwise inclusion with a vertex in its source has a retraction that is constant
outside the image. -/
theorem IsComponentwiseMono.exists_retraction (hf : IsComponentwiseMono f) (a : A _⦋0⦌) :
    ∃ r : B ⟶ A, f ≫ r = 𝟙 A ∧ ∀ (L : SimplexCategory) (s : B.obj (op L)),
      s ∉ Set.range (f.app (op L)) →
        r.app (op L) s = A.map (SimplexCategory.const L ⦋0⦌ 0).op a := by
  let ρ : ∀ L, B.obj L → A.obj L := fun L s =>
    if h : s ∈ Set.range (f.app L) then h.choose
    else A.map (SimplexCategory.const L.unop ⦋0⦌ 0).op a
  have hρ : ∀ L s, s ∈ Set.range (f.app L) → f.app L (ρ L s) = s := fun L s h => by
    simp only [ρ, dif_pos h]; exact h.choose_spec
  refine ⟨{ app := fun L => TypeCat.ofHom (ρ L), naturality := fun L L' θ => ?_ }, ?_,
    fun L s h => dif_neg h⟩
  · refine ConcreteCategory.hom_ext _ _ fun s => ?_
    change ρ L' (B.map θ s) = A.map θ (ρ L s)
    by_cases h : s ∈ Set.range (f.app L)
    · refine hf.1 L' ?_
      rw [NatTrans.naturality_apply f θ, hρ L s h, hρ]
      exact ⟨A.map θ (ρ L s), (NatTrans.naturality_apply f θ _).trans (by rw [hρ L s h])⟩
    · have h' : B.map θ s ∉ Set.range (f.app L') := fun h' => h <| by
        refine (hf.mem_range_iff (L := L.unop) s (θ.unop.toOrderHom 0)).2 ?_
        rw [← vertex_map]
        exact (hf.mem_range_iff (L := L'.unop) _ 0).1 h'
      simp only [ρ, dif_neg h, dif_neg h']
      rw [← Functor.map_comp_apply]
      exact congrArg (fun φ => A.map φ a) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  · exact SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun t =>
      hf.1 L (hρ L _ ⟨t, rfl⟩)

/-- A map out of a componentwise inclusion whose composite is bijective on path components carries
the image exactly to the components met. -/
theorem IsComponentwiseMono.mapπ₀_mem_range_iff (hf : IsComponentwiseMono f) {P : SSet.{u}}
    {j : B ⟶ P} (hj : IsWeakEquivalence j) (b : B _⦋0⦌) :
    SSet.π₀.mk (j.app (op ⦋0⦌) b) ∈ Set.range (SSet.mapπ₀ (f ≫ j)) ↔
      b ∈ Set.range (f.app (op ⦋0⦌)) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
    have h : SSet.π₀.mk (f.app (op ⦋0⦌) a) = SSet.π₀.mk b := hj.bijective_mapπ₀.1 (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      exact (SSet.mapπ₀_mk (f ≫ j) a).symm.trans hc)
    exact (hf.mem_range_of_π₀_mk_eq h).1 ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨SSet.π₀.mk a, SSet.mapπ₀_mk _ _⟩

/-- Restricted to the components met, a weak equivalence out of the target of a componentwise
inclusion is a weak equivalence out of its source. -/
theorem IsComponentwiseMono.isWeakEquivalence_components (hf : IsComponentwiseMono f)
    {P : SSet.{u}} (j : B ⟶ P) (hj : IsWeakEquivalence j)
    (h : SSet.Subcomplex.range (f ≫ j) ≤
      componentsSubcomplex _ (Set.range (SSet.mapπ₀ (f ≫ j)))) :
    IsWeakEquivalence (SSet.Subcomplex.lift (f ≫ j) h) := by
  let g := componentsSubcomplex _ (Set.range (SSet.mapπ₀ (f ≫ j)))
  let j' : A ⟶ (g : SSet.{u}) := SSet.Subcomplex.lift (f ≫ j) h
  rcases isEmpty_or_nonempty (A _⦋0⦌) with hA | ⟨⟨a⟩⟩
  · have hA' : ∀ L, IsEmpty (A.obj L) := fun L =>
      ⟨fun s => hA.false (vertex (n := L.unop) s 0)⟩
    have hg : ∀ L, IsEmpty (g.obj L) := fun L => ⟨fun s => by
      obtain ⟨c, -⟩ := s.2 0
      obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective c
      exact hA.false b⟩
    have : ∀ L, IsIso (j'.app L) := fun L => (isIso_iff_bijective _).2
      ⟨fun s => (hA' L).elim s, fun s => (hg L).elim s⟩
    have : IsIso j' := NatIso.isIso_of_isIso_app _
    exact isWeakEquivalence_of_isIso j'
  · obtain ⟨r, hr, hr'⟩ := hf.exists_retraction a
    obtain ⟨s, hs, hs'⟩ := (isComponentwiseMono_componentsSubcomplex
      (Set.range (SSet.mapπ₀ (f ≫ j)))).exists_retraction (j'.app (op ⦋0⦌) a)
    have w : r ≫ j' = j ≫ s := ?_
    · exact IsWeakEquivalence.of_retractArrow (f := j') (f' := j)
        { i := Arrow.homMk f g.ι (SSet.Subcomplex.lift_ι (f ≫ j) h).symm
          r := Arrow.homMk r s w
          retract := Arrow.hom_ext _ _ hr hs } hj
    refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun b => ?_
    change j'.app L (r.app L b) = s.app L (j.app L b)
    by_cases hb : b ∈ Set.range (f.app L)
    · obtain ⟨t, rfl⟩ := hb
      exact (congrArg (j'.app L) (ConcreteCategory.congr_hom (NatTrans.congr_app hr L) t)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hs L) (j'.app L t)).symm
    · have hjb : j.app L b ∉ Set.range (g.ι.app L) := by
        rintro ⟨⟨p, hp⟩, rfl : p = _⟩
        refine hb ((hf.mem_range_iff (L := L.unop) b 0).2 ((hf.mapπ₀_mem_range_iff hj _).1 ?_))
        have : SSet.π₀.mk (vertex (n := L.unop) (j.app L b) 0) ∈
            Set.range (SSet.mapπ₀ (f ≫ j)) := hp 0
        rwa [show vertex (n := L.unop) (j.app L b) 0 = j.app (op ⦋0⦌) (vertex (n := L.unop) b 0)
          from (NatTrans.naturality_apply j _ b).symm] at this
      refine (congrArg (j'.app L) (hr' L.unop b hb)).trans ?_
      exact (NatTrans.naturality_apply j' _ a).trans (hs' L.unop _ hjb).symm

open NUpleSimplicialSpace in
/-- Along a levelwise weak equivalence to Kan complexes, a full componentwise inclusion is
replaced by one of Kan complexes, compatibly with a levelwise weak equivalence of the sources. -/
theorem exists_componentwise_replacement {n k : ℕ} {A' A P : NUpleSimplicialSpace.{u} (n + k)}
    (f : A' ⟶ A) (j : A ⟶ P) (hf : ∀ M, IsComponentwiseMono (f.app M)) (hk : IsFull k f)
    (kP : ∀ M, SSet.KanComplex (P.obj M)) (hj : ∀ M, IsWeakEquivalence (j.app M)) :
    ∃ (P' : NUpleSimplicialSpace.{u} (n + k)) (g : P' ⟶ P) (j' : A' ⟶ P'),
      j' ≫ g = f ≫ j ∧ (∀ M, IsComponentwiseMono (g.app M)) ∧ IsFull k g ∧
        (∀ M, SSet.KanComplex (P'.obj M)) ∧ ∀ M, IsWeakEquivalence (j'.app M) := by
  let S : ∀ M, Set (SSet.π₀ (P.obj M)) := fun M => Set.range (SSet.mapπ₀ (f.app M ≫ j.app M))
  have hS : ∀ {M M'} (φ : M ⟶ M') (c : SSet.π₀ (P.obj M)), c ∈ S M →
      SSet.mapπ₀ (P.map φ) c ∈ S M' := by
    rintro M M' φ _ ⟨a, rfl⟩
    refine ⟨SSet.mapπ₀ (A'.map φ) a, ?_⟩
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    simp only [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((f ≫ j).naturality φ) (op ⦋0⦌)) a)
  have hmap : ∀ {M M'} (φ : M ⟶ M'),
      SSet.Subcomplex.range ((componentsSubcomplex _ (S M)).ι ≫ P.map φ) ≤
        componentsSubcomplex _ (S M') := by
    rintro M M' φ L _ ⟨⟨s, hs⟩, rfl⟩ i
    have := hS φ _ (hs i)
    rw [SSet.mapπ₀_mk] at this
    rwa [show (P.map φ).app (op ⦋0⦌) (vertex (n := L.unop) s i) =
      vertex (n := L.unop) ((P.map φ).app L s) i from
        NatTrans.naturality_apply (P.map φ) (SimplexCategory.const ⦋0⦌ L.unop i).op s] at this
  let P' : NUpleSimplicialSpace.{u} (n + k) :=
    { obj := fun M => componentsSubcomplex _ (S M)
      map := fun φ => SSet.Subcomplex.lift _ (hmap φ)
      map_id := fun M => by
        rw [← cancel_mono (componentsSubcomplex _ (S M)).ι, SSet.Subcomplex.lift_ι,
          P.map_id,
          Category.comp_id, Category.id_comp]
      map_comp := fun {M M' M''} φ ψ => by
        rw [← cancel_mono (componentsSubcomplex _ (S M'')).ι, SSet.Subcomplex.lift_ι,
          Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι,
          Category.assoc, ← P.map_comp] }
  let g : P' ⟶ P :=
    { app := fun M => (componentsSubcomplex _ (S M)).ι
      naturality := fun M M' φ => SSet.Subcomplex.lift_ι _ (hmap φ) }
  have hle : ∀ M,
      SSet.Subcomplex.range (f.app M ≫ j.app M) ≤ componentsSubcomplex _ (S M) := by
    rintro M L _ ⟨t, rfl⟩ i
    exact ⟨SSet.π₀.mk (vertex (n := L.unop) t i), (SSet.mapπ₀_mk _ _).trans
      (congrArg SSet.π₀.mk (NatTrans.naturality_apply (f.app M ≫ j.app M) _ t))⟩
  let j' : A' ⟶ P' :=
    { app := fun M => SSet.Subcomplex.lift (f.app M ≫ j.app M) (hle M)
      naturality := fun M M' φ => by
        rw [← cancel_mono (componentsSubcomplex _ (S M')).ι]
        simp only [Category.assoc, P', SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc]
        exact (f ≫ j).naturality φ }
  refine ⟨P', g, j', NatTrans.ext (funext fun M => SSet.Subcomplex.lift_ι _ (hle M)),
    fun M => isComponentwiseMono_componentsSubcomplex _, fun K q c hc => ?_,
    fun M => have := kP M; kanComplex_componentsSubcomplex _,
    fun M => (hf M).isWeakEquivalence_components _ (hj M) (hle M)⟩
  refine ⟨⟨c, mem_componentsSubcomplex_of_vertex 0 ?_⟩, rfl⟩
  obtain ⟨a, ha⟩ := (hj _).bijective_mapπ₀.2 (SSet.π₀.mk (vertex c 0))
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  rw [SSet.mapπ₀_mk] at ha
  rw [← ha]
  refine ((hf _).mapπ₀_mem_range_iff (hj _) a).2 (hk K ⦋0⦌ a fun M φ i hi hφ => ?_)
  refine ((hf _).mapπ₀_mem_range_iff (hj _) _).1 ?_
  obtain ⟨⟨p, hp⟩, hpc⟩ := hc M φ i hi hφ
  obtain rfl : p = (P.map φ.op).app (op q) c := hpc
  have h₁ : SSet.π₀.mk ((j.app (op M)).app (op ⦋0⦌) ((A.map φ.op).app (op ⦋0⦌) a)) =
      SSet.π₀.mk (vertex ((P.map φ.op).app (op q) c) 0) := by
    have e := congrArg (SSet.mapπ₀ (P.map φ.op)) ha
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
    refine (Eq.trans ?_ e).trans
      (congrArg SSet.π₀.mk (NatTrans.naturality_apply (P.map φ.op) _ c))
    exact congrArg SSet.π₀.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app (j.naturality φ.op) (op ⦋0⦌)) a)
  rw [h₁]
  exact hp 0

end HigherCat
