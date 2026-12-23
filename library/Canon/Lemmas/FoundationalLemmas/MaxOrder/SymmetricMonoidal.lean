/-
Families in a semilattice with a least element, as a symmetric monoidal infinity-category.
-/
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.InfinityCat.FinPointedQuasicategory
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.FinPointedArrowsFibration
import Canon.Lemmas.SSet.NerveCocartesianEdge
import Canon.Lemmas.SSet.NerveCocartesianLift
import Canon.Lemmas.SSet.UliftUniverse

/-!
# A semilattice with a least element as a symmetric monoidal ∞-category

A semilattice `M` with a least element is a symmetric monoidal category under the join.  In its
category of operators a morphism `(a₁, …, aₘ) → (b₁, …, bₙ)` is a pointed map `f` with `aᵢ ≤ bⱼ`
whenever `f i = j`.

## Main results

* `FoundationalLemmas.MaxOrder.isSymmetricMonoidal_proj`: the nerve of this category over
  `N(Fin∗)` is a symmetric monoidal ∞-category.
* `FoundationalLemmas.MaxOrder.isIsofibration_proj`: it is an isofibration over `N(Fin∗)`.
-/

open CategoryTheory SSet Simplicial Opposite

namespace FoundationalLemmas.MaxOrder

variable {M : Type} [SemilatticeSup M] [OrderBot M]

/-- A finite family in `M`. -/
structure Family (M : Type) where
  /-- The number of members. -/
  card : FinPointed
  /-- The members. -/
  val : Fin card → M

/-- A morphism of families is a pointed map that does not decrease the members. -/
instance : Category (Family M) where
  Hom x y := {f : x.card ⟶ y.card //
    ∀ i j, f.hom.toFun (some i) = some j → x.val i ≤ y.val j}
  id x := ⟨𝟙 _, fun i j h => by rw [Option.some_injective _ h]⟩
  comp {x y z} f g := ⟨f.1 ≫ g.1, fun i k h => by
    change g.1.hom.toFun (f.1.hom.toFun (some i)) = some k at h
    cases hf : f.1.hom.toFun (some i) with
    | none =>
      rw [hf, show g.1.hom.toFun none = none from g.1.hom.map_point] at h
      exact absurd h (by simp)
    | some j => exact (f.2 i j hf).trans (g.2 j k (by rwa [hf] at h))⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (M)

/-- The functor to the finite pointed sets that keeps the index sets. -/
abbrev forget : Family M ⥤ FinPointed where
  obj x := x.card
  map f := f.1

/-- The nerve of the category of families. -/
abbrev total : SSet.{0} := uliftFunctor.{0}.obj (nerve (Family M))

/-- The map from the nerve of the category of families to `N(Fin∗)`. -/
abbrev proj : total M ⟶ finPointedNerve.{0} := uliftFunctor.{0}.map (nerveMap (forget M))

variable {M}

/-- The edge of a morphism of families. -/
abbrev edge {x y : Family M} (f : x ⟶ y) : (total M) _⦋1⦌ := ULift.up (ComposableArrows.mk₁ f)

/-- The joins of a family over the fibres of a pointed map. -/
def push {X Y : FinPointed} (f : X ⟶ Y) (a : Fin X → M) (j : Fin Y) : M :=
  (Finset.univ.filter fun i => f.hom.toFun (some i) = some j).sup a

/-- The joins over the fibres are the least family that the pointed map does not decrease to. -/
theorem push_le_iff {X Y : FinPointed} (f : X ⟶ Y) (a : Fin X → M) (b : Fin Y → M) :
    (∀ j, push f a j ≤ b j) ↔ ∀ i j, f.hom.toFun (some i) = some j → a i ≤ b j :=
  ⟨fun h i j hij => (Finset.le_sup (f := a) (by simp [hij])).trans (h j),
    fun h j => Finset.sup_le fun i hi => h i j (Finset.mem_filter.1 hi).2⟩

/-- The morphism from a family to the joins over the fibres of a pointed map. -/
def toPush {X Y : FinPointed} (f : X ⟶ Y) (a : Fin X → M) :
    (⟨X, a⟩ : Family M) ⟶ ⟨Y, push f a⟩ :=
  ⟨f, (push_le_iff f a _).1 fun _ => le_rfl⟩

/-- The projection `ρʲ` sends exactly the `j`-th member to the member of `⟨1⟩`. -/
theorem proj_toFun_eq_some_iff {n : ℕ} (j i : Fin n) (k : Fin 1) :
    (FinPointed.proj n j).hom.toFun (some i) = some k ↔ i = j := by
  change (if i = j then some (0 : Fin 1) else none) = some k ↔ i = j
  simp [Subsingleton.elim (0 : Fin 1) k]

/-- The join over the fibre of the projection `ρʲ` is the `j`-th member. -/
theorem push_proj {n : ℕ} (j : Fin n) (a : Fin n → M) :
    push (FinPointed.proj n j) a = fun _ => a j :=
  funext fun k => le_antisymm
    (Finset.sup_le fun i hi => by
      rw [(proj_toFun_eq_some_iff j i k).1 (Finset.mem_filter.1 hi).2])
    (Finset.le_sup (f := a)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (proj_toFun_eq_some_iff j j k).2 rfl⟩))

omit [OrderBot M] in
/-- The edge of a morphism lies over the edge of its pointed map. -/
theorem proj_edge {x y : Family M} (f : x ⟶ y) :
    (proj M).app _ (edge f) = ULift.up (ComposableArrows.mk₁ f.1) :=
  ULift.ext _ _ (nerveMap_app_mk₁ (forget M) f)

/-- An edge is coCartesian exactly when its target consists of the joins over the fibres. -/
theorem isCocartesianEdge_edge_iff {x y : Family M} (f : x ⟶ y) :
    IsCocartesianEdge (proj M) (edge f) ↔ y.val = push f.1 x.val := by
  constructor
  · intro hc
    obtain ⟨h, -, hh⟩ := exists_lift_of_isCocartesianEdge_uliftFunctor_nerveMap (forget M) f hc
      (z := ⟨y.card, push f.1 x.val⟩) (toPush f.1 x.val) (𝟙 _) (Category.comp_id _)
    have h2 : h.1 = 𝟙 _ := hh
    funext j
    refine le_antisymm (h.2 j j ?_) ((push_le_iff f.1 x.val y.val).2 f.2 j)
    rw [h2]
    rfl
  · intro hy
    refine isCocartesianEdge_uliftFunctor_nerveMap (forget M) f fun z g w hw => ?_
    have hw' : f.1 ≫ w = g.1 := hw
    have hle : ∀ j k, w.hom.toFun (some j) = some k → y.val j ≤ z.val k := fun j k hjk => by
      rw [hy]
      exact Finset.sup_le fun i hi => g.2 i k (by
        rw [← hw']
        change w.hom.toFun (f.1.hom.toFun (some i)) = _
        rw [(Finset.mem_filter.1 hi).2, hjk])
    exact ⟨⟨w, hle⟩, ⟨rfl, Subtype.ext hw'⟩, fun h hh => Subtype.ext hh.1⟩

omit [OrderBot M] in
/-- An edge over the edge of a pointed map is the edge of a morphism over this map. -/
theorem exists_edge_eq {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n) (e : (total M) _⦋1⦌)
    (he : (proj M).app _ e = finStarEdge g) :
    ∃ (a : Fin m → M) (b : Fin n → M)
      (f : (⟨FinPointed.of m, a⟩ : Family M) ⟶ ⟨FinPointed.of n, b⟩), f.1 = g ∧ e = edge f := by
  obtain ⟨e⟩ := e
  obtain ⟨⟨X, a⟩, ⟨Y, b⟩, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have he' := (proj_edge φ).symm.trans he
  obtain rfl : X = FinPointed.of m :=
    congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => (z.down.obj 0 : ℕ)) he'
  obtain rfl : Y = FinPointed.of n :=
    congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => (z.down.obj 1 : ℕ)) he'
  have h := CategoryTheory.Functor.congr_hom (congrArg ULift.down he')
    (homOfLE (Fin.zero_le (1 : Fin 2)))
  exact ⟨a, b, φ, h.trans (by simp; rfl), rfl⟩

variable (M)

omit [OrderBot M] in
/-- The nerve of families is an inner fibration over `N(Fin∗)`. -/
theorem innerFibrations_proj : innerFibrations (proj M) :=
  (InfinityCat.quasicategory_iff_innerFibrations (ψ := Iso.refl (total M)) (p := proj M)
    (q := proj M ≫ InfinityCat.nfinIso.inv) (by simp)).1 inferInstance

variable {M}

/-- Every edge of `N(Fin∗)` out of the image of a vertex has a coCartesian lift at the vertex. -/
theorem exists_isCocartesianEdge_proj (x : (total M) _⦋0⦌) (g : finPointedNerve.{0} _⦋1⦌)
    (hg : finPointedNerve.{0}.δ 1 g = (proj M).app _ x) :
    ∃ f : (total M) _⦋1⦌,
      (total M).δ 1 f = x ∧ (proj M).app _ f = g ∧ IsCocartesianEdge (proj M) f := by
  obtain ⟨x⟩ := x
  obtain ⟨⟨X, a⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨g⟩ := g
  obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective g
  obtain rfl : b = X := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hg
  exact ⟨edge (toPush φ a), ULift.ext _ _ (ComposableArrows.ext₀ rfl), proj_edge _,
    (isCocartesianEdge_edge_iff _).2 rfl⟩

omit [OrderBot M] in
/-- The pointed map of the identification of two equal families. -/
theorem eqToHom_val {x y : Family M} (e : x = y) :
    (eqToHom e).1 = eqToHom (congrArg Family.card e) := by
  subst e
  rfl

omit [OrderBot M] in
/-- The pointed maps compose. -/
theorem comp_val {x y z : Family M} (f : x ⟶ y) (g : y ⟶ z) : (f ≫ g).1 = f.1 ≫ g.1 := rfl

/-- A chain takes equal steps to maps that agree up to the identifications of the objects. -/
theorem map_congr {m : ℕ} (t : ComposableArrows FinPointed m) {a b a' b' : Fin (m + 1)}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    t.map (homOfLE h) = eqToHom (congrArg t.obj ha) ≫ t.map (homOfLE h') ≫
      eqToHom (congrArg t.obj hb.symm) := by
  subst ha hb
  simp

omit [OrderBot M] in
/-- A simplex of the nerve of families is determined by its vertices and its pointed maps. -/
theorem simplex_ext {k : ℕ} {s t : ComposableArrows (Family M) k}
    (hπ : s ⋙ forget M = t ⋙ forget M) (hv : ∀ a, s.obj a = t.obj a) : s = t := by
  refine CategoryTheory.Functor.ext hv fun a b g => Subtype.ext ?_
  have h := CategoryTheory.Functor.congr_hom hπ g
  change (s.map g).1 = (eqToHom (hv a)).1 ≫ (t.map g).1 ≫ (eqToHom (hv b).symm).1
  rw [eqToHom_val, eqToHom_val]
  exact h

omit [OrderBot M] in
/-- A map into the nerve of families is determined by its values at vertices and by its composite
to `N(Fin∗)`. -/
theorem hom_ext_vertices {A : SSet.{0}} {f g : A ⟶ total M} (h : f ≫ proj M = g ≫ proj M)
    (hv : ∀ y : A _⦋0⦌, f.app _ y = g.app _ y) : f = g := by
  ext m y
  induction m using Opposite.rec with | op m => ?_
  refine ULift.ext _ _ (simplex_ext
    (congrArg (fun φ : A ⟶ finPointedNerve.{0} => (φ.app _ y).down) h) fun a => ?_)
  have hc := hv (A.map (SimplexCategory.const ⦋0⦌ m a).op y)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at hc
  exact congrArg (fun z : (total M) _⦋0⦌ => z.down.obj 0) hc

omit [OrderBot M] in
/-- A simplex of families over a chain of pointed maps lies over the simplex of this chain. -/
theorem symm_comp_proj {m : ℕ} {w : ComposableArrows (Family M) m}
    {t : finPointedNerve.{0} _⦋m⦌} (h : w ⋙ forget M = t.down) :
    SSet.yonedaEquiv.symm (ULift.up w : (total M) _⦋m⦌) ≫ proj M = SSet.yonedaEquiv.symm t :=
  (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ (ULift.ext _ _ h))

omit [OrderBot M] in
/-- A map into the nerve of families gives, on an edge, a morphism between the families at its
end points over the pointed map of the edge. -/
theorem exists_hom_of_edge {m : ℕ} {K : (Δ[m] : SSet.{0}).Subcomplex}
    {σ : (K : SSet.{0}) ⟶ total M} {t : finPointedNerve.{0} _⦋m⦌}
    (ht : K.ι ≫ SSet.yonedaEquiv.symm t = σ ≫ proj M) {a b : Fin (m + 1)} (hab : a ≤ b)
    (hm : stdSimplex.edge m a b hab ∈ K.obj _) {x y : Family M}
    (hma : stdSimplex.obj₀Equiv.symm a ∈ K.obj _) (hmb : stdSimplex.obj₀Equiv.symm b ∈ K.obj _)
    (hx : (σ.app _ ⟨_, hma⟩).down.obj 0 = x) (hy : (σ.app _ ⟨_, hmb⟩).down.obj 0 = y)
    (hxc : x.card = t.down.obj a) (hyc : y.card = t.down.obj b) :
    ∃ g : x ⟶ y, g.1 = eqToHom hxc ≫ t.down.map (homOfLE hab) ≫ eqToHom hyc.symm := by
  have h0 : (σ.app _ ⟨_, hm⟩).down.obj 0 = (σ.app _ ⟨_, hma⟩).down.obj 0 := by
    have := NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ⟨_, hm⟩
    refine (congrArg (fun z : (total M) _⦋0⦌ => z.down.obj 0) this).symm.trans ?_
    congr 3
  have h1 : (σ.app _ ⟨_, hm⟩).down.obj 1 = (σ.app _ ⟨_, hmb⟩).down.obj 0 := by
    have := NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ⟨_, hm⟩
    refine (congrArg (fun z : (total M) _⦋0⦌ => z.down.obj 0) this).symm.trans ?_
    congr 3
  have he := congrArg (fun φ : (K : SSet.{0}) ⟶ finPointedNerve.{0} => (φ.app _ ⟨_, hm⟩).down) ht
  obtain rfl := h0.trans hx
  obtain rfl := h1.trans hy
  refine ⟨(σ.app _ ⟨_, hm⟩).down.hom, ?_⟩
  exact (CategoryTheory.Functor.congr_hom he.symm (homOfLE (Fin.zero_le (1 : Fin 2))))

omit [OrderBot M] in
/-- Families at the objects of a chain of pointed maps, joined by morphisms over the maps of the
chain, form a simplex of the nerve of families. -/
theorem exists_simplex {m : ℕ} (t : ComposableArrows FinPointed m) (F : Fin (m + 1) → Family M)
    (hF : ∀ a, (F a).card = t.obj a) (h : ∀ a b (hab : a ≤ b), ∃ g : F a ⟶ F b,
      g.1 = eqToHom (hF a) ≫ t.map (homOfLE hab) ≫ eqToHom (hF b).symm) :
    ∃ s : ComposableArrows (Family M) m, s ⋙ forget M = t ∧ ∀ a, s.obj a = F a := by
  choose g hg using h
  exact ⟨
    { obj := F
      map := fun u => g _ _ (leOfHom u)
      map_id := fun a => Subtype.ext (by
        rw [hg, show homOfLE (le_refl a) = 𝟙 a from rfl, t.map_id]
        simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
        rfl)
      map_comp := fun u w => Subtype.ext (by
        change (g _ _ _).1 = (g _ _ _).1 ≫ (g _ _ _).1
        rw [hg, hg, hg, ← homOfLE_comp (leOfHom u) (leOfHom w), t.map_comp]
        simp) },
    CategoryTheory.Functor.ext hF fun a b u => hg a b (leOfHom u), fun _ => rfl⟩

/-- The coCartesian lifts of the projections `ρⁱ` at a vertex over `⟨n⟩` form a limit cone
relative to `N(Fin∗)`. -/
theorem isDiscreteRelativeLimit_proj (n : ℕ) (x : (total M) _⦋0⦌)
    (e : Fin n → (total M) _⦋1⦌) (hx : (proj M).app _ x = finStarVertex n)
    (he : ∀ i, (total M).δ 1 (e i) = x ∧
      (proj M).app _ (e i) = finStarEdge (FinPointed.proj n i) ∧
      IsCocartesianEdge (proj M) (e i)) :
    IsDiscreteRelativeLimit (proj M) x e := by
  obtain ⟨x⟩ := x
  obtain ⟨⟨X, v⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : X = n :=
    congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => (z.down.obj 0 : ℕ)) hx
  have key : ∀ i, ∃ f : (⟨FinPointed.of X, v⟩ : Family M) ⟶ ⟨FinPointed.of 1, fun _ => v i⟩,
      f.1 = FinPointed.proj X i ∧ e i = edge f := by
    intro i
    obtain ⟨h1, h2, h3⟩ := he i
    obtain ⟨a, b, f, hf, hef⟩ := exists_edge_eq _ _ h2
    rw [hef] at h1 h3
    have ha : (⟨FinPointed.of X, a⟩ : Family M) = ⟨FinPointed.of X, v⟩ :=
      congrArg (fun z : (total M) _⦋0⦌ => z.down.obj 0) h1
    obtain rfl : a = v := eq_of_heq (Family.mk.inj ha).2
    have hb : b = push (FinPointed.proj X i) a := hf ▸ (isCocartesianEdge_edge_iff f).1 h3
    rw [push_proj] at hb
    subst hb
    exact ⟨f, hf, hef⟩
  choose f hf he' using key
  obtain rfl : e = fun i => edge (f i) := funext he'
  intro k ω₀ σ τ₀ τ hω hσe hσω hτ₀ hτ hττ
  obtain ⟨t₀, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ₀
  choose t ht using fun i => SSet.yonedaEquiv.symm.surjective (τ i)
  obtain rfl : τ = fun i => SSet.yonedaEquiv.symm (t i) := funext fun i => (ht i).symm
  obtain ⟨T₀, rfl⟩ : ∃ T₀ : ComposableArrows FinPointed (k + 1), t₀ = ULift.up T₀ := ⟨t₀.down, rfl⟩
  obtain ⟨T, rfl⟩ : ∃ T : Fin X → ComposableArrows FinPointed (k + 2),
      t = fun i => ULift.up (T i) := ⟨fun i => (t i).down, rfl⟩
  have hδ : ∀ i, finPointedNerve.{0}.δ (Fin.last (k + 2)) (ULift.up (T i)) = ULift.up T₀ :=
      fun i => by
    apply SSet.yonedaEquiv.symm.injective
    rw [← hττ i]
    exact (SSet.yonedaEquiv_symm_naturality_left _ _).symm
  have mem₀ : ∀ a : Fin (k + 2), stdSimplex.obj₀Equiv.symm a ∈ (boundary.{0} (k + 1)).obj _ :=
    fun a => by rw [boundary_obj_eq_univ 0 (k + 1) (by omega)]; trivial
  have memL : ∀ a : Fin (k + 3),
      stdSimplex.obj₀Equiv.symm a ∈ (horn.{0} (k + 2) (Fin.last _)).obj _ :=
    fun a => by rw [horn_obj_zero]; trivial
  let F : Fin (k + 2) → Family M := fun a => (ω₀.app _ ⟨_, mem₀ a⟩).down.obj 0
  let G : Fin X → Fin (k + 3) → Family M := fun i a => ((σ i).app _ ⟨_, memL a⟩).down.obj 0
  have hF : ∀ a, (F a).card = T₀.obj a := fun a =>
    (congrArg (fun φ : (∂Δ[k + 1] : SSet.{0}) ⟶ finPointedNerve.{0} =>
      (φ.app _ ⟨_, mem₀ a⟩).down.obj 0) hτ₀).symm
  have hG : ∀ i a, (G i a).card = (T i).obj a := fun i a =>
    (congrArg (fun φ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) ⟶ finPointedNerve.{0} =>
      (φ.app _ ⟨_, memL a⟩).down.obj 0) (hτ i)).symm
  have hGF : ∀ i a, G i a.castSucc = F a := fun i a =>
    congrArg (fun z : (total M) _⦋0⦌ => z.down.obj 0) (hσω i _ ⟨_, mem₀ a⟩ ⟨_, memL a.castSucc⟩
      (stdSimplex.obj₀Equiv.injective (Fin.succAbove_last_apply a).symm))
  have hFlast : F (Fin.last (k + 1)) = ⟨FinPointed.of X, v⟩ :=
    congrArg (fun z : (total M) _⦋0⦌ => z.down.obj 0) (hω ⟨_, mem₀ _⟩ rfl)
  have hGlast : ∀ i, G i (Fin.last (k + 2)) = ⟨FinPointed.of 1, fun _ => v i⟩ := fun i => by
    have hl := congrArg ((total M).δ 0) (hσe i)
    rw [← δ_naturality_apply] at hl
    refine Eq.trans ?_ (congrArg (fun z : (total M) _⦋0⦌ => z.down.obj 0) hl)
    change ((σ i).app _ _).down.obj 0 = _
    congr 3
    exact Subtype.ext (stdSimplex.obj₀Equiv.injective rfl)
  have hGedge : ∀ i a, ∃ g : G i a ⟶ G i (Fin.last _),
      g.1 = eqToHom (hG i a) ≫ (T i).map (homOfLE (Fin.le_last a)) ≫
        eqToHom (hG i (Fin.last _)).symm := fun i a =>
    exists_hom_of_edge (t := ULift.up (T i)) (hτ i) (Fin.le_last a)
        ((mem_horn_iff_notMem_range _ _).2
      ⟨if a = 0 then 1 else 0, by split_ifs <;> simp [Fin.ext_iff], by
        rintro ⟨l, hl⟩
        fin_cases l
        · change a = _ at hl
          split_ifs at hl with ha
          · subst ha; exact absurd hl (by simp)
          · exact ha hl
        · change Fin.last (k + 2) = _ at hl
          split_ifs at hl with ha <;> exact absurd hl (by simp [Fin.ext_iff])⟩)
      (memL a) (memL _) rfl rfl (hG i a) (hG i (Fin.last _))
  have hcast : ∀ i a b (hab : a ≤ b), T₀.map (homOfLE hab) =
      eqToHom ((congrArg (fun z : finPointedNerve.{0} _⦋k + 1⦌ => z.down.obj a) (hδ i)).symm.trans
          (congrArg (T i).obj (Fin.succAbove_last_apply a))) ≫
        (T i).map (homOfLE (show a.castSucc ≤ b.castSucc from hab)) ≫
          eqToHom ((congrArg (T i).obj (Fin.succAbove_last_apply b)).symm.trans
            (congrArg (fun z : finPointedNerve.{0} _⦋k + 1⦌ => z.down.obj b) (hδ i))) := by
    intro i a b hab
    rw [CategoryTheory.Functor.congr_hom (congrArg ULift.down (hδ i).symm) (homOfLE hab)]
    change eqToHom _ ≫ (T i).map (homOfLE ((Fin.strictMono_succAbove _).monotone hab)) ≫
      eqToHom _ = _
    rw [map_congr (T i) (Fin.succAbove_last_apply a) (Fin.succAbove_last_apply b)
      ((Fin.strictMono_succAbove _).monotone hab) (show a.castSucc ≤ b.castSucc from hab)]
    simp only [Category.assoc]
    erw [eqToHom_trans_assoc, eqToHom_trans]
  have hFhom : ∀ a b (hab : a ≤ b), ∃ g : F a ⟶ F b,
      g.1 = eqToHom (hF a) ≫ T₀.map (homOfLE hab) ≫ eqToHom (hF b).symm := by
    intro a b hab
    by_cases hb : b = Fin.last (k + 1)
    · subst hb
      refine ⟨⟨_, fun p q hpq => ?_⟩, rfl⟩
      obtain ⟨j, hj⟩ : ∃ j : Fin X, j = Fin.cast (congrArg Family.card hFlast) q := ⟨_, rfl⟩
      obtain ⟨g, hg⟩ := hGedge j a.castSucc
      have hedge : (T j).map (homOfLE (Fin.le_last (Fin.last (k + 1)).castSucc)) =
          eqToHom ((hG j _).symm.trans (congrArg Family.card ((hGF j _).trans hFlast))) ≫
            FinPointed.proj X j ≫
              eqToHom (((congrArg Family.card (hGlast j)).symm).trans (hG j _)) := by
        have h := congrArg (fun φ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) ⟶ finPointedNerve.{0} =>
          (φ.app _ (horn.edge (k + 2) (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc
            (Fin.last (k + 2)) (Fin.le_last _) (by
              rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
              exact Finset.card_le_two.trans (by omega)))).down) (hτ j)
        exact CategoryTheory.Functor.congr_hom (h.trans
            ((congrArg (fun z => ((proj M).app _ z).down)
          (hσe j)).trans (congrArg ULift.down ((he j).2.1))))
            (homOfLE (Fin.zero_le (1 : Fin 2)))
      let g' : F a ⟶ (⟨FinPointed.of 1, fun _ => v j⟩ : Family M) :=
        eqToHom (hGF j a).symm ≫ g ≫ eqToHom (hGlast j)
      have hg' : g'.1 = (eqToHom (hF a) ≫ T₀.map (homOfLE hab) ≫ eqToHom (hF _).symm) ≫
          eqToHom (congrArg Family.card hFlast) ≫ FinPointed.proj X j := by
        simp only [g', comp_val, eqToHom_val, hg]
        rw [← homOfLE_comp (show a.castSucc ≤ (Fin.last (k + 1)).castSucc from hab)
          (Fin.le_last _), Functor.map_comp, hedge, hcast j a _ hab]
        simp
      have hto : ∀ {A B : FinPointed} (e : A = B) (q : Fin A),
          (eqToHom e).hom.toFun (some q) =
            some (Fin.cast (congrArg (fun Z : FinPointed => (Z : ℕ)) e) q) := by
        rintro A B rfl q
        rfl
      have hval : ∀ {x y : Family M} (e : x = y) (q : Fin x.card),
          x.val q = y.val (Fin.cast (congrArg Family.card e) q) := by
        rintro x y rfl q
        rfl
      refine (g'.2 p (0 : Fin 1) ?_).trans_eq
        ((congrArg v hj).trans (hval hFlast q).symm)
      rw [hg']
      refine (congrArg (fun o => (FinPointed.proj X j).hom.toFun
        ((eqToHom (congrArg Family.card hFlast) :
          (F (Fin.last (k + 1))).card ⟶ FinPointed.of X).hom.toFun o)) hpq).trans ?_
      refine (congrArg (FinPointed.proj X j).hom.toFun (hto _ q)).trans ?_
      exact (proj_toFun_eq_some_iff j _ 0).2 hj.symm
    · obtain ⟨g, hg⟩ := exists_hom_of_edge hτ₀ hab ((mem_boundary_iff_notMem_range _).2
        ⟨Fin.last (k + 1), by
          rintro ⟨l, hl⟩
          fin_cases l
          · exact hb (le_antisymm (Fin.le_last b) (hl ▸ hab))
          · exact hb hl⟩) (mem₀ a) (mem₀ b) rfl rfl (hF a) (hF b)
      exact ⟨g, hg⟩
  obtain ⟨w, hw, hwobj⟩ := exists_simplex T₀ F hF hFhom
  have hωv : ∀ a, ULift.up (ComposableArrows.mk₀ (w.obj a)) = ω₀.app _ ⟨_, mem₀ a⟩ := fun a =>
    ULift.ext _ _ (ComposableArrows.ext₀ (hwobj a))
  refine ⟨SSet.yonedaEquiv.symm (ULift.up w : (total M) _⦋k + 1⦌), ?_, ?_, fun i => ?_⟩
  · refine hom_ext_vertices ?_ fun y => ?_
    · rw [Category.assoc, ← hτ₀]
      congr 1
      exact symm_comp_proj hw
    · obtain ⟨y, hy⟩ := y
      obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      refine Eq.trans ?_ (hωv a)
      exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  · exact symm_comp_proj hw
  · have hGhom : ∀ a b (hab : a ≤ b), ∃ g : G i a ⟶ G i b,
        g.1 = eqToHom (hG i a) ≫ (T i).map (homOfLE hab) ≫ eqToHom (hG i b).symm := by
      intro a b hab
      rcases b.eq_castSucc_or_eq_last with ⟨b', rfl⟩ | rfl
      · obtain ⟨a', rfl⟩ : ∃ a', a = Fin.castSucc a' :=
          ⟨⟨a, lt_of_le_of_lt (Fin.le_def.1 hab) b'.isLt⟩, rfl⟩
        obtain ⟨g, hg⟩ := hFhom a' b' hab
        refine ⟨eqToHom (hGF i a') ≫ g ≫ eqToHom (hGF i b').symm, ?_⟩
        rw [comp_val, comp_val, eqToHom_val, eqToHom_val, hg, hcast i a' b' hab]
        simp
      · exact hGedge i a
    obtain ⟨w', hw', hw'obj⟩ := exists_simplex (T i) (G i) (hG i) hGhom
    refine ⟨SSet.yonedaEquiv.symm (ULift.up w' : (total M) _⦋k + 2⦌), ?_, ?_, ?_⟩
    · refine hom_ext_vertices ?_ fun y => ?_
      · rw [Category.assoc, ← hτ i]
        congr 1
        exact symm_comp_proj hw' 
      · obtain ⟨y, hy⟩ := y
        obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
        exact ULift.ext _ _ (ComposableArrows.ext₀ (hw'obj a))
    · exact symm_comp_proj hw' 
    · refine hom_ext_vertices ?_ fun y => ?_
      · rw [Category.assoc]
        refine Eq.trans ?_ ((hττ i).trans ?_)
        · congr 1
          exact symm_comp_proj hw'
        · exact (symm_comp_proj hw).symm
      · obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
        exact ULift.ext _ _ (ComposableArrows.ext₀
          ((congrArg w'.obj (Fin.succAbove_last_apply a)).trans
            ((hw'obj _).trans ((hGF i a).trans (hwobj a).symm))))

/-- Vertices over `⟨1⟩` are the targets of coCartesian lifts of the projections `ρⁱ` at one
vertex over `⟨n⟩`. -/
theorem exists_isCocartesianEdge_members (n : ℕ) (c : Fin n → (total M) _⦋0⦌)
    (hc : ∀ i, (proj M).app _ (c i) = finStarVertex 1) :
    ∃ (x : (total M) _⦋0⦌) (e : Fin n → (total M) _⦋1⦌),
      (proj M).app _ x = finStarVertex n ∧
        ∀ i, (total M).δ 1 (e i) = x ∧ (total M).δ 0 (e i) = c i ∧
          (proj M).app _ (e i) = finStarEdge (FinPointed.proj n i) ∧
            IsCocartesianEdge (proj M) (e i) := by
  have key : ∀ i, ∃ a : M, (c i).down.obj 0 = ⟨FinPointed.of 1, fun _ => a⟩ := by
    intro i
    have h : ((c i).down.obj 0).card = FinPointed.of 1 :=
      congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) (hc i)
    revert h
    generalize (c i).down.obj 0 = y
    obtain ⟨Y, b⟩ := y
    rintro rfl
    exact ⟨b (0 : Fin 1), congrArg (Family.mk _) (funext fun k => by
      rw [show k = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _])⟩
  choose a ha using key
  refine ⟨ULift.up (ComposableArrows.mk₀ ⟨FinPointed.of n, a⟩),
    fun i => edge (⟨FinPointed.proj n i, fun k j h => by
        rw [(proj_toFun_eq_some_iff i k j).1 h]⟩ :
      (⟨FinPointed.of n, a⟩ : Family M) ⟶ ⟨FinPointed.of 1, fun _ => a i⟩), rfl,
    fun i => ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
      ULift.ext _ _ (ComposableArrows.ext₀ (ha i).symm), proj_edge _,
      (isCocartesianEdge_edge_iff _).2 (push_proj i a).symm⟩⟩

variable (M)

/-- The nerve of the category of operators of a semilattice with a least element, under the
join, is a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_proj : IsSymmetricMonoidalInfinityCategory (proj M) :=
  ⟨⟨innerFibrations_proj M, exists_isCocartesianEdge_proj⟩, innerFibrations_proj M,
    fun x g _ hx => exists_isCocartesianEdge_proj x g hx, isDiscreteRelativeLimit_proj,
    exists_isCocartesianEdge_members⟩

/-- The map from the nerve of families to its lift of universe. -/
def toTotal : nerve (Family M) ⟶ total M where
  app _ := ↾ULift.up
  naturality _ _ _ := rfl

/-- The map from the lift of universe back to the nerve of families. -/
def fromTotal : total M ⟶ nerve (Family M) where
  app _ := ↾ULift.down
  naturality _ _ _ := rfl

omit [OrderBot M] in
/-- The edge of an isomorphism of families is invertible. -/
theorem isInvertibleEdge_edge {x y : Family M} (f : x ⟶ y) [IsIso f] :
    (total M).IsInvertibleEdge (edge f) := by
  obtain ⟨I⟩ := isInvertibleEdge_nerve_mk₁ f
  exact ⟨(I.map (toTotal M)).ofEq rfl⟩

/-- The nerve of families is an isofibration over `N(Fin∗)`: a family is moved along a bijection
of the index sets by an isomorphism of families. -/
theorem isIsofibration_proj : IsIsofibration (proj M) := by
  refine ⟨innerFibrations_proj M, fun x e he hi => ?_⟩
  obtain ⟨x⟩ := x
  obtain ⟨⟨X, v⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  have := isIso_of_isInvertibleEdge_finPointedNerve e hi
  obtain ⟨e⟩ := e
  obtain ⟨X', Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : X' = X := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) he
  have hφ : IsIso φ := this
  have hinv : ∀ j i, (inv φ).hom.toFun (some j) = some i → push φ v j ≤ v i := fun j i h =>
    Finset.sup_le fun k hk => by
      have h1 := congrArg (fun g => g.hom.toFun (some k)) (IsIso.hom_inv_id φ)
      change (inv φ).hom.toFun (φ.hom.toFun (some k)) = some k at h1
      rw [(Finset.mem_filter.1 hk).2, h] at h1
      rw [Option.some_injective _ h1]
  let f : (⟨X', v⟩ : Family M) ⟶ ⟨Y, push φ v⟩ := toPush φ v
  have : IsIso f := ⟨⟨⟨inv φ, hinv⟩, Subtype.ext (IsIso.hom_inv_id φ),
    Subtype.ext (IsIso.inv_hom_id φ)⟩⟩
  exact ⟨edge f, ULift.ext _ _ (ComposableArrows.ext₀ rfl), proj_edge f, isInvertibleEdge_edge M f⟩

end FoundationalLemmas.MaxOrder
