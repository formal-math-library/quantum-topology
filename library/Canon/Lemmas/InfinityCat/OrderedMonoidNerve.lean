import Canon.Lemmas.InfinityCat.OrderedMonoidFamilies
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.NerveLift
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# The nerve of the families in an ordered monoid

The nerve of the families in an ordered monoid over the nerve of ordered maps of pointed finite
sets: coCartesian edges, inert lifts, fibres over one point, and morphisms as vertices and edges
of the mapping space from two points to one.
-/

namespace InfinityCat.CommutingObjectsSanity

/-- The monotone maps of `false ≤ true` to itself: two constants and the identity. -/
inductive Endo where
  | low : Endo
  | ident : Endo
  | high : Endo

namespace Endo

/-- Composition: a constant absorbs what it follows. -/
def comp : (Endo → Endo → Endo)
  | Endo.low, _ => Endo.low
  | Endo.ident, x => x
  | Endo.high, _ => Endo.high

instance : Monoid Endo where
  mul := comp
  one := Endo.ident
  mul_assoc := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
  one_mul _ := rfl
  mul_one x := by cases x <;> rfl

/-- The height in the pointwise order. -/
def height : (Endo → ℕ)
  | Endo.low => 0
  | Endo.ident => 1
  | Endo.high => 2

instance : PartialOrder Endo :=
  PartialOrder.lift height fun x y h => by cases x <;> cases y <;> first | rfl | cases h

instance : MulLeftMono Endo :=
  ⟨fun x y z (h : height y ≤ height z) => show height (comp x y) ≤ height (comp x z) by
    cases x <;> cases y <;> cases z <;> simp_all [comp, height]⟩

instance : MulRightMono Endo :=
  ⟨fun x y z (h : height y ≤ height z) => show height (comp y x) ≤ height (comp z x) by
    cases x <;> cases y <;> cases z <;> simp_all [comp, height]⟩

end Endo

end InfinityCat.CommutingObjectsSanity

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace CommutingObjectsSanity

open OrderedMap MonoidFam

/-! ### Nerves of faithful functors -/

/-- A map to the nerve of a category lifts along a faithful functor as soon as objects over the
vertices and morphisms over the edges are given. -/
theorem exists_lift_faithful {E B : Type} [Category.{0} E] [Category.{0} B] (P : E ⥤ B)
    [P.Faithful] {A : SSet.{0}} (b : A ⟶ nerve B) (obj : A _⦋0⦌ → E)
    (hmap : ∀ {s t : A _⦋0⦌} (e : SSet.Edge s t), ∃ f : obj s ⟶ obj t,
      ComposableArrows.mk₁ (P.map f) = b.app _ e.edge) :
    ∃ h : A ⟶ nerve E, h ≫ nerveMap P = b ∧ ∀ a, h.app _ a = ComposableArrows.mk₀ (obj a) := by
  choose map hmap using @hmap
  have uniq : ∀ {s t : A _⦋0⦌} (f g : obj s ⟶ obj t), (ComposableArrows.mk₁ (P.map f) =
      ComposableArrows.mk₁ (P.map g)) → f = g := fun f g h => by
    obtain ⟨_, _, h⟩ := (mk₁_eq_mk₁_iff _ _).1 h
    exact P.map_injective (by simpa using h)
  have hid : ∀ a, map (SSet.Edge.id a) = 𝟙 (obj a) := fun a => by
    apply uniq
    rw [hmap]
    have h0 : b.app _ a = ComposableArrows.mk₀ (P.obj (obj a)) := by
      have h := congrArg (fun e : (nerve B) _⦋1⦌ => (nerve B).δ 1 e) (hmap (SSet.Edge.id a))
      simp only [← δ_naturality_apply, SSet.Edge.src_eq] at h
      exact h.symm.trans (ComposableArrows.ext₀ rfl)
    rw [P.map_id, SSet.Edge.id_edge, σ_naturality_apply, h0]
    exact nerve.σ₀_mk₀_eq _
  have hcomp : ∀ {r s t : A _⦋0⦌} {e₁ : SSet.Edge r s} {e₂ : SSet.Edge s t}
      {e₃ : SSet.Edge r t}, SSet.Edge.CompStruct e₁ e₂ e₃ → map e₁ ≫ map e₂ = map e₃ := by
    intro r s t e₁ e₂ e₃ c
    apply uniq
    rw [hmap e₃, P.map_comp, ← c.d₁, δ_naturality_apply]
    obtain ⟨a₀, a₁, a₂, u, v, ht⟩ := ComposableArrows.mk₂_surjective (b.app _ c.simplex)
    have h₂ := hmap e₁
    have h₀ := hmap e₂
    rw [← c.d₂, δ_naturality_apply, ht, nerve.δ₂_mk₂_eq] at h₂
    rw [← c.d₀, δ_naturality_apply, ht, nerve.δ₀_mk₂_eq] at h₀
    rw [ht, nerve.δ₁_mk₂_eq]
    obtain ⟨k₀, k₁, hu⟩ := (mk₁_eq_mk₁_iff _ _).1 h₂
    subst k₀ k₁
    obtain ⟨_, k₂, hv⟩ := (mk₁_eq_mk₁_iff _ _).1 h₀
    subst k₂
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hu hv
    rw [hu, hv]
  refine ⟨nerveLift obj map hid hcomp, nerve_hom_ext_of_edges fun z => ?_,
    nerveLift_app_zero obj map hid hcomp⟩
  change (nerveMap P).app _ ((nerveLift obj map hid hcomp).app _ (SSet.Edge.mk' z).edge) = _
  rw [nerveLift_app_edge, nerveMap_app_mk₁]
  exact hmap _

/-- Two maps to the nerve of a category that agree on vertices and after a faithful functor are
equal. -/
theorem hom_ext_faithful {E B : Type} [Category.{0} E] [Category.{0} B] (P : E ⥤ B) [P.Faithful]
    {A : SSet.{0}} {f g : A ⟶ nerve E} (h₀ : ∀ a : A _⦋0⦌, f.app _ a = g.app _ a)
    (h : f ≫ nerveMap P = g ≫ nerveMap P) : f = g := by
  refine nerve_hom_ext_of_edges fun z => ?_
  have e₁ := h₀ (A.δ 1 z)
  have e₀ := h₀ (A.δ 0 z)
  rw [δ_naturality_apply, δ_naturality_apply] at e₁ e₀
  have eP := congrArg (fun k : A ⟶ nerve B => k.app _ z) h
  obtain ⟨a, b, u, hu⟩ := ComposableArrows.mk₁_surjective (f.app _ z)
  obtain ⟨c, d, v, hv⟩ := ComposableArrows.mk₁_surjective (g.app _ z)
  change (nerveMap P).app _ (f.app _ z) = (nerveMap P).app _ (g.app _ z) at eP
  rw [hu, hv] at e₁ e₀ eP ⊢
  obtain rfl : a = c := congrArg (fun s : ComposableArrows E 0 => s.obj 0) e₁
  obtain rfl : b = d := congrArg (fun s : ComposableArrows E 0 => s.obj 0) e₀
  rw [nerveMap_app_mk₁, nerveMap_app_mk₁] at eP
  obtain ⟨_, _, h'⟩ := (mk₁_eq_mk₁_iff _ _).1 eP
  rw [P.map_injective (by simpa using h' : P.map u = P.map v)]

/-! ### The ∞-operad of ordered maps -/

/-- The map to pointed finite sets of the ordered maps. -/
abbrev r : nerve OrderedMap ⟶ NFin.{0} :=
  nerveMap OrderedMap.forget

/-- The ordered map over an inert map. -/
noncomputable def inertLift {m n : ℕ} (g : Fin m → Option (Fin n))
    (hg : ∀ j, ∃! i, g i = some j) : (⟨m⟩ : OrderedMap) ⟶ ⟨n⟩ where
  map := g
  fibre j := [(hg j).exists.choose]
  nodup _ := List.nodup_singleton _
  mem_fibre i j := by
    rw [List.mem_singleton]
    exact ⟨fun h => h ▸ (hg j).exists.choose_spec,
      fun h => (hg j).unique h (hg j).exists.choose_spec⟩

/-- The fibres of an ordered map over an inert map are single points. -/
theorem exists_fibre_eq_singleton {x y : OrderedMap} (f : x ⟶ y)
    (hf : FinPtd.IsInert.{0} (OrderedMap.forget.map f)) :
    ∃ g : Fin y.card → Fin x.card, ∀ j, f.fibre j = [g j] := by
  refine ⟨fun j => (hf j).exists.choose, fun j => ?_⟩
  have hp : (f.fibre j).Perm [(hf j).exists.choose] :=
    (List.perm_ext_iff_of_nodup (f.nodup j) (List.nodup_singleton _)).2 fun i => by
      refine (f.mem_fibre i j).trans ⟨fun h => List.mem_singleton.2
        ((hf j).unique h (hf j).exists.choose_spec), fun h => ?_⟩
      rw [List.mem_singleton.1 h]
      exact (hf j).exists.choose_spec
  exact List.perm_singleton.1 hp

/-- An ordered map over an inert map is coCartesian over pointed finite sets. -/
theorem isCoCartesian_of_inert {x y : OrderedMap} (f : x ⟶ y)
    (hf : FinPtd.IsInert.{0} (OrderedMap.forget.map f)) ⦃z : OrderedMap⦄ (h : x ⟶ z)
    (w : OrderedMap.forget.obj y ⟶ OrderedMap.forget.obj z)
    (hw : OrderedMap.forget.map f ≫ w = OrderedMap.forget.map h) :
    ∃! k : y ⟶ z, OrderedMap.forget.map k = w ∧ f ≫ k = h := by
  obtain ⟨g, hg⟩ := exists_fibre_eq_singleton f hf
  have gf : ∀ j, f.map (g j) = some j := fun j => (f.mem_fibre _ j).1 (by simp [hg])
  have hh : ∀ i, (f.map i).bind w = h.map i := congrFun hw
  have hwg : ∀ j : Fin y.card, w j = h.map (g j) := fun j =>
    (congrArg (fun o => Option.bind o w) (gf j)).symm.trans (hh (g j))
  have back : ∀ i j, f.map i = some j → g j = i := fun i j e =>
    (hf j).unique (gf j) e
  have hl : ∀ l : List (Fin x.card), (∀ i ∈ l, (f.map i).isSome) →
      (l.filterMap f.map).map g = l := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hl a List.mem_cons_self)
      rw [List.filterMap_cons_some hj, List.map_cons, back a j hj,
        ih fun i hi => hl i (List.mem_cons_of_mem a hi)]
  have hsome : ∀ k, ∀ i ∈ h.fibre k, (f.map i).isSome := fun k i hi => by
    have e := (h.mem_fibre i k).1 hi
    rw [← hh] at e
    obtain ⟨j, hj, -⟩ := Option.bind_eq_some_iff.1 e
    simp [hj]
  have flat : ∀ l : List (Fin y.card), l.flatMap f.fibre = l.map g := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, ih, hg, List.map_cons, List.singleton_append]
  let k : y ⟶ z :=
    { map := w
      fibre := fun l => (h.fibre l).filterMap f.map
      nodup := fun l => List.Nodup.of_map g (by rw [hl _ (hsome l)]; exact h.nodup l)
      mem_fibre := fun j l => by
        refine List.mem_filterMap.trans (Iff.trans ?_
          ((h.mem_fibre (g j) l).trans (Iff.of_eq (congrArg (· = some l) (hwg j).symm))))
        exact ⟨fun ⟨i, hi, hij⟩ => back i j hij ▸ hi, fun hi => ⟨g j, hi, gf j⟩⟩ }
  refine ⟨k, ⟨rfl, OrderedMap.hom_ext (funext fun l =>
    (flat _).trans (hl _ (hsome l)))⟩, ?_⟩
  rintro k' ⟨-, hk'⟩
  have ginj : Function.Injective g := fun a b e =>
    Option.some_injective _ ((gf a).symm.trans ((congrArg f.map e).trans (gf b)))
  refine OrderedMap.hom_ext (funext fun l => ginj.list_map ?_)
  change (k'.fibre l).map g = ((h.fibre l).filterMap f.map).map g
  rw [hl _ (hsome l), ← flat, ← hk']
  rfl

/-- The ordered map over `ρⁱ`. -/
def rho (n : ℕ) (i : Fin n) : (⟨n⟩ : OrderedMap) ⟶ ⟨1⟩ where
  map := FinPtd.rho.{0} n i
  fibre _ := [i]
  nodup _ := List.nodup_singleton _
  mem_fibre a b := by
    obtain rfl := Subsingleton.elim b 0
    rw [List.mem_singleton]
    change a = i ↔ (if a = i then some (0 : Fin 1) else none) = some 0
    split_ifs with h
    · exact iff_of_true h rfl
    · exact iff_of_false h nofun

/-- The maps `ρⁱ` are inert. -/
theorem isInert_rho (n : ℕ) (i : Fin n) : FinPtd.IsInert.{0} (FinPtd.rho.{0} n i) := fun j => by
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine ⟨i, if_pos rfl, fun a ha => ?_⟩
  by_contra h
  change (if a = i then some (0 : Fin 1) else none) = some 0 at ha
  rw [if_neg h] at ha
  exact nomatch ha

/-- The fibre of an ordered map over `ρⁱ`. -/
theorem fibre_of_rho {n : ℕ} {i : Fin n} {f : (⟨n⟩ : OrderedMap) ⟶ ⟨1⟩}
    (hf : f.map = FinPtd.rho.{0} n i) : f.fibre (0 : Fin 1) = [i] := by
  have : f = rho n i := hom_ext_of_injective hf fun a b j ha hb => by
    rw [hf] at ha hb
    exact (isInert_rho n i j).unique ha hb
  rw [this]
  rfl

/-- Maps to a family over `⟨n⟩` are families of maps to its members. -/
theorem existsUnique_of_rho {n : ℕ} (f : ∀ _ : Fin n, (⟨n⟩ : OrderedMap) ⟶ ⟨1⟩)
    (hf : ∀ i, (f i).map = FinPtd.rho.{0} n i) (Y : OrderedMap)
    (β : OrderedMap.forget.obj Y ⟶ OrderedMap.forget.obj ⟨n⟩) (g : ∀ _ : Fin n, Y ⟶ ⟨1⟩)
    (hg : ∀ i, OrderedMap.forget.map (g i) = β ≫ OrderedMap.forget.map (f i)) :
    ∃! h : Y ⟶ ⟨n⟩, OrderedMap.forget.map h = β ∧ ∀ i, h ≫ f i = g i := by
  have hmem : ∀ a j, a ∈ (g j).fibre (0 : Fin 1) ↔ β a = some j := fun a j => by
    refine ((g j).mem_fibre a (0 : Fin 1)).trans ?_
    have e : (g j).map a = (β a).bind (f j).map := congrFun (hg j) a
    constructor
    · intro h
      obtain ⟨b, hb, hbj⟩ := Option.bind_eq_some_iff.1 (e.symm.trans h)
      have h' := ((f j).mem_fibre b (0 : Fin 1)).2 hbj
      rw [fibre_of_rho (hf j)] at h'
      exact hb.trans (congrArg some (List.eq_of_mem_singleton h'))
    · intro h
      refine e.trans (Option.bind_eq_some_iff.2 ⟨j, h, ?_⟩)
      rw [hf]
      exact if_pos rfl
  let h : Y ⟶ ⟨n⟩ :=
    { map := β
      fibre := fun j => (g j).fibre (0 : Fin 1)
      nodup := fun j => (g j).nodup _
      mem_fibre := fun a j => hmem a j }
  refine ⟨h, ⟨rfl, fun i => OrderedMap.hom_ext (funext fun b => ?_)⟩, ?_⟩
  · obtain rfl := Subsingleton.elim b 0
    change ((f i).fibre (0 : Fin 1)).flatMap _ = _
    rw [fibre_of_rho (hf i), List.flatMap_singleton]
  · rintro h' ⟨-, hh'⟩
    refine OrderedMap.hom_ext (funext fun j => ?_)
    have e : (h' ≫ f j).fibre (0 : Fin 1) = (g j).fibre (0 : Fin 1) := by rw [hh']
    change ((f j).fibre (0 : Fin 1)).flatMap h'.fibre = _ at e
    rwa [fibre_of_rho (hf j), List.flatMap_singleton] at e

/-- An edge out of a vertex over `ρⁱ`, as a morphism. -/
theorem exists_morphism {D : Type} [Category.{0} D] (P : D ⥤ FinPtd.{0}) {X : D} {n : ℕ}
    (hn : P.obj X = FinPtd.of n) {i : Fin n} {e : (nerve D) _⦋1⦌}
    (h₁ : (nerve D).δ 1 e = ComposableArrows.mk₀ X)
    (h₂ : (nerveMap P).app _ e = (NFin.rho.{0} n i).edge) :
    ∃ (Y : D) (hY : P.obj Y = FinPtd.of 1) (f : X ⟶ Y), e = ComposableArrows.mk₁ f ∧
      P.map f = eqToHom hn ≫ FinPtd.rho.{0} n i ≫ eqToHom hY.symm := by
  obtain ⟨A, B, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : A = X := congrArg (fun s : ComposableArrows D 0 => s.obj 0) h₁
  have h₂' : ComposableArrows.mk₁ (P.map f) = ComposableArrows.mk₁ (FinPtd.rho.{0} n i) :=
    (nerveMap_app_mk₁ P f).symm.trans h₂
  obtain ⟨_, hB, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 h₂'
  exact ⟨B, hB, f, rfl, hf⟩

/-- An inert map of pointed finite sets out of a vertex, as a map. -/
theorem exists_inert {D : Type} [Category.{0} D] (P : D ⥤ FinPtd.{0}) (X : D)
    (g : NFin.{0} _⦋1⦌) (hg : NFin.IsInertEdge g)
    (h : NFin.δ 1 g = (nerveMap P).app (op ⦋0⦌) (ComposableArrows.mk₀ X)) :
    ∃ (k : ℕ) (α : P.obj X ⟶ FinPtd.of k), g = ComposableArrows.mk₁ α ∧
      FinPtd.IsInert.{0} α := by
  obtain ⟨A, ⟨k⟩, α, rfl⟩ := ComposableArrows.mk₁_surjective g
  obtain rfl : A = P.obj X := congrArg (fun s : ComposableArrows FinPtd.{0} 0 => s.obj 0) h
  exact ⟨k, α, rfl, hg⟩

/-- The only colour. -/
def colour : (underlying r : SSet.{0}) _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ ⟨1⟩, (Subcomplex.mem_ofSimplex_obj_iff _ _).2
    ⟨𝟙 _, ComposableArrows.ext₀ rfl⟩⟩

/-- The underlying ∞-category of the ∞-operad of ordered maps is a contractible Kan complex. -/
theorem trivialFibrations_underlying_r :
    trivialFibrations (toUnit (underlying r : SSet.{0})) := by
  refine (trivialFibrations_toUnit_iff_boundary _).2 fun n s => ?_
  have hsub : ∀ Δ, Subsingleton ((underlying r : SSet.{0}).obj Δ) := fun Δ => ⟨fun a b => by
    obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 a.2
    obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 b.2
    obtain rfl := Subsingleton.elim φ ψ
    have hab : a.1 ⋙ OrderedMap.forget = b.1 ⋙ OrderedMap.forget := hφ.symm.trans hψ
    have hobj : ∀ i, a.1.obj i = b.1.obj i := fun i =>
      congrArg OrderedMap.mk (congrArg FinPtd.card
        (congrArg (fun F : ComposableArrows FinPtd.{0} _ => F.obj i) hab))
    refine Subtype.ext (ComposableArrows.ext hobj fun i hi => ?_)
    have h1 : ∀ i, b.1.obj i = ⟨1⟩ := fun i =>
      congrArg OrderedMap.mk (congrArg FinPtd.card
        (congrArg (fun F : ComposableArrows FinPtd.{0} _ => F.obj i) hψ.symm))
    have key : ∀ {X Y : OrderedMap} (f g : X ⟶ Y), X = ⟨1⟩ →
        OrderedMap.forget.map f = OrderedMap.forget.map g → f = g := fun f g hX h => by
      subst hX
      exact hom_ext_of_injective h fun p q _ _ _ => Subsingleton.elim (α := Fin 1) p q
    refine key _ _ ((hobj _).trans (h1 _)) ?_
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom hab _⟩
  refine ⟨const colour, ?_⟩
  ext Δ t
  exact (hsub Δ).elim _ _

/-! ### The monoidal category of an ordered monoid -/

variable {M : Type} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- The map to the ordered maps of the families in an ordered monoid. -/
abbrev q (M : Type) [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M] :
    nerve (MonoidFam M) ⟶ nerve OrderedMap :=
  nerveMap (MonoidFam.proj M)

/-- A morphism of families is coCartesian over the ordered maps exactly when the members of its
target are the ordered products. -/
theorem isCoCartesianEdge_q_iff {A B : MonoidFam M} (f : A ⟶ B) :
    IsCoCartesianEdge (q M) (ComposableArrows.mk₁ f) ↔ push f.1 A.mem = B.mem := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  constructor
  · intro hf
    obtain ⟨h, ⟨hh, -⟩, -⟩ := hf (z := ⟨B.index, push f.1 A.mem⟩) ⟨f.1, fun _ => le_rfl⟩ (𝟙 _)
      (Category.comp_id f.1)
    funext j
    refine le_antisymm (f.2 j) ?_
    have h2 := h.2 j
    rw [show h.1 = 𝟙 B.index from hh, push_id] at h2
    exact h2
  · intro hf C g (w : B.index ⟶ C.index) hw
    have hw' : f.1 ≫ w = g.1 := hw
    refine ⟨⟨w, fun l => ?_⟩, ⟨rfl, Subtype.ext hw'⟩,
      fun h hh => (MonoidFam.proj M).map_injective hh.1⟩
    rw [← hf, ← push_comp, hw']
    exact g.2 l

/-- The families in an ordered monoid form a coCartesian fibration over the ordered maps. -/
theorem isCoCartesianFibration_q : IsCoCartesianFibration (q M) := by
  refine ⟨innerFibration_nerveMap _, fun x e hs => ?_⟩
  obtain ⟨X, Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨A, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : X = A.index := congrArg (fun s : ComposableArrows OrderedMap 0 => s.obj 0) hs
  refine ⟨ComposableArrows.mk₁ (show A ⟶ (⟨Y, push φ A.mem⟩ : MonoidFam M) from
    ⟨φ, fun _ => le_rfl⟩), ComposableArrows.ext₀ rfl, nerveMap_app_mk₁ (MonoidFam.proj M) _,
    (isCoCartesianEdge_q_iff _).2 rfl⟩

/-- A morphism over an inert map whose target has the ordered products as members is
coCartesian over pointed finite sets. -/
theorem isCoCartesianEdge_inert {A B : MonoidFam M} (f : A ⟶ B)
    (hi : FinPtd.IsInert.{0} (OrderedMap.forget.map f.1)) (hf : push f.1 A.mem = B.mem) :
    IsCoCartesianEdge (nerveMap (MonoidFam.proj M ⋙ OrderedMap.forget))
      (ComposableArrows.mk₁ f) := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  intro C g w hw
  obtain ⟨k, ⟨hk, hfk⟩, huk⟩ := isCoCartesian_of_inert f.1 hi g.1 w hw
  refine ⟨⟨k, fun l => ?_⟩, ⟨hk, Subtype.ext hfk⟩,
    fun h hh => Subtype.ext (huk h.1 ⟨hh.1, congrArg Subtype.val hh.2⟩)⟩
  rw [← hf, ← push_comp, hfk]
  exact g.2 l

/-- The morphism over `ρⁱ` to a member. -/
def member {n : ℕ} (a : Fin n → M) (i : Fin n) :
    (⟨⟨n⟩, a⟩ : MonoidFam M) ⟶ ⟨⟨1⟩, fun _ => a i⟩ :=
  ⟨rho n i, fun _ => (List.prod_singleton (x := a i)).le⟩

/-- The morphism to a member is coCartesian over pointed finite sets. -/
theorem isCoCartesianEdge_member {n : ℕ} (a : Fin n → M) (i : Fin n) :
    IsCoCartesianEdge (nerveMap (MonoidFam.proj M ⋙ OrderedMap.forget))
      (ComposableArrows.mk₁ (member a i)) :=
  isCoCartesianEdge_inert _ (isInert_rho n i) (funext fun _ => List.prod_singleton)

/-- An edge over `ρⁱ` out of a family ends at one element, at least the member; if it is
coCartesian it is the member. -/
theorem exists_of_edge_rho {n : ℕ} {i : Fin n} (a : Fin n → M) {e : (nerve (MonoidFam M)) _⦋1⦌}
    (h₁ : (nerve (MonoidFam M)).δ 1 e = ComposableArrows.mk₀ ⟨⟨n⟩, a⟩)
    (h₂ : (q M ≫ r).app _ e = (NFin.rho.{0} n i).edge) (h₃ : IsCoCartesianEdge (q M ≫ r) e) :
    ∃ f : (⟨⟨n⟩, a⟩ : MonoidFam M) ⟶ ⟨⟨1⟩, fun _ => a i⟩, e = ComposableArrows.mk₁ f ∧
      f.1.map = FinPtd.rho.{0} n i := by
  obtain ⟨⟨⟨l⟩, b⟩, hl, f, rfl, hfm⟩ :=
    exists_morphism (MonoidFam.proj M ⋙ OrderedMap.forget) (X := ⟨⟨n⟩, a⟩) rfl h₁ h₂
  obtain rfl : l = 1 := congrArg FinPtd.card hl
  have hf : f.1.map = FinPtd.rho.{0} n i :=
    hfm.trans ((Category.id_comp _).trans (Category.comp_id _))
  have hb : b = fun _ => a i := by
    funext j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    obtain ⟨h, ⟨hh, -⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff
      (MonoidFam.proj M ⋙ OrderedMap.forget) f).1 h₃ (member a i) (𝟙 _)
      ((Category.comp_id _).trans hf)
    have e1 : a i ≤ b 0 := by
      have := f.2 (0 : Fin 1)
      rw [push, fibre_of_rho hf, List.map_singleton, List.prod_singleton] at this
      exact this
    have hh1 : h.1 = 𝟙 (⟨1⟩ : OrderedMap) :=
      hom_ext_of_injective hh fun p p' _ _ _ => Subsingleton.elim (α := Fin 1) p p'
    have e2 := h.2 (0 : Fin 1)
    rw [hh1, push_id] at e2
    exact le_antisymm e2 e1
  subst hb
  exact ⟨f, rfl, hf⟩

/-- An element, as an object of the monoidal category. -/
def obj (c : M) : (underlying (q M ≫ r) : SSet.{0}) _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ (⟨⟨1⟩, fun _ => c⟩ : MonoidFam M),
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, ComposableArrows.ext₀ rfl⟩⟩

/-- The two ways to order two points. -/
def order (b : Bool) : (⟨2⟩ : OrderedMap) ⟶ ⟨1⟩ where
  map := FinPtd.fold.{0} 2
  fibre _ := if b then [1, 0] else [0, 1]
  nodup _ := by cases b <;> simp
  mem_fibre i j := by
    obtain rfl := Subsingleton.elim j 0
    exact iff_of_true (by cases b <;> fin_cases i <;> simp) rfl

/-- An active ordered map to one point is one of the two orders. -/
theorem eq_order {φ : (⟨2⟩ : OrderedMap) ⟶ ⟨1⟩} (h : φ.map = FinPtd.fold.{0} 2) :
    φ = order false ∨ φ = order true := by
  have hp : (φ.fibre (0 : Fin 1)).Perm [0, 1] :=
    (List.perm_ext_iff_of_nodup (φ.nodup _) (by simp)).2 fun i => iff_of_true
      ((φ.mem_fibre i (0 : Fin 1)).2 (by rw [h]; rfl)) (by fin_cases i <;> simp)
  have hl : (φ.fibre (0 : Fin 1)).length = 2 := hp.length_eq
  have hn := φ.nodup (0 : Fin 1)
  match hf : φ.fibre (0 : Fin 1), hl with
  | [a, b], _ =>
    rw [hf] at hn
    have hab : a ≠ b := by simpa using hn
    have ext : ∀ c, φ.fibre (0 : Fin 1) = (order c).fibre (0 : Fin 1) → φ = order c := fun c e =>
      OrderedMap.hom_ext (funext fun j => by rw [Subsingleton.elim j 0]; exact e)
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact .inl (ext false hf)
    · exact .inr (ext true hf)
    · exact absurd rfl hab

/-- The vertex over two points. -/
abbrev two : (nerve OrderedMap) _⦋0⦌ :=
  ComposableArrows.mk₀ ⟨2⟩

/-- The vertex over one point. -/
abbrev one : (nerve OrderedMap) _⦋0⦌ :=
  ComposableArrows.mk₀ ⟨1⟩

/-- Opposite edges of the underlying ∞-category join equal objects. -/
theorem eq_of_edges {s t : (underlying (q M ≫ r) : SSet.{0}) _⦋0⦌} (e : SSet.Edge s t)
    (g : SSet.Edge t s) : s = t := by
  have key : ∀ {s t : (underlying (q M ≫ r) : SSet.{0}) _⦋0⦌} (e : SSet.Edge s t), ∃ a b : M,
      s.1 = ComposableArrows.mk₀ (⟨⟨1⟩, fun _ => a⟩ : MonoidFam M) ∧
      t.1 = ComposableArrows.mk₀ (⟨⟨1⟩, fun _ => b⟩ : MonoidFam M) ∧ a ≤ b := by
    intro s t e
    obtain ⟨χ, hχ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.edge.2
    obtain ⟨⟨⟨m⟩, a⟩, ⟨⟨l⟩, b⟩, f, hf⟩ := ComposableArrows.mk₁_surjective e.edge.1
    rw [hf] at hχ
    have hχ' : (nerve FinPtd.{0}).map χ.op (NFin.pt.{0} 1) = ComposableArrows.mk₁
        ((MonoidFam.proj M ⋙ OrderedMap.forget).map f) := hχ.trans (nerveMap_app_mk₁ (MonoidFam.proj M ⋙ OrderedMap.forget) f)
    have h1 : (nerve FinPtd.{0}).map χ.op (NFin.pt.{0} 1) =
        ComposableArrows.mk₁ (𝟙 (FinPtd.of.{0} 1)) := by
      rw [Subsingleton.elim χ (SimplexCategory.σ 0)]
      exact nerve.σ₀_mk₀_eq _
    obtain ⟨hm, hl, hff⟩ := (mk₁_eq_mk₁_iff _ _).1 (hχ'.symm.trans h1)
    obtain rfl : m = 1 := congrArg FinPtd.card hm
    obtain rfl : l = 1 := congrArg FinPtd.card hl
    refine ⟨a (0 : Fin 1), b (0 : Fin 1), ?_, ?_, ?_⟩
    · have h := congrArg Subtype.val e.src_eq
      refine h.symm.trans (ComposableArrows.ext₀ ?_)
      change (e.edge.1 : ComposableArrows (MonoidFam M) 1).obj 0 = _
      rw [hf]
      exact congrArg (MonoidFam.mk ⟨1⟩) (funext fun j => congrArg a (Subsingleton.elim _ _))
    · have h := congrArg Subtype.val e.tgt_eq
      refine h.symm.trans (ComposableArrows.ext₀ ?_)
      change (e.edge.1 : ComposableArrows (MonoidFam M) 1).obj 1 = _
      rw [hf]
      exact congrArg (MonoidFam.mk ⟨1⟩) (funext fun j => congrArg b (Subsingleton.elim _ _))
    · have hid : f.1 = 𝟙 (⟨1⟩ : OrderedMap) :=
        hom_ext_of_injective (hff.trans ((Category.id_comp _).trans (Category.comp_id _)))
          fun p p' _ _ _ => Subsingleton.elim (α := Fin 1) p p'
      have h2 := f.2 (0 : Fin 1)
      rw [hid, push_id] at h2
      exact h2
  obtain ⟨a, b, ha, hb, hab⟩ := key e
  obtain ⟨b', a', hb', ha', hba⟩ := key g
  have inj : ∀ {u v : M}, ComposableArrows.mk₀ (⟨⟨1⟩, fun _ => u⟩ : MonoidFam M) =
      ComposableArrows.mk₀ ⟨⟨1⟩, fun _ => v⟩ → u = v := fun {u v} h => by
    have h' : (⟨⟨1⟩, fun _ => u⟩ : MonoidFam M) = ⟨⟨1⟩, fun _ => v⟩ :=
      congrArg (fun s : ComposableArrows (MonoidFam M) 0 => s.obj 0) h
    simp only [MonoidFam.mk.injEq, heq_eq_eq, true_and] at h'
    exact congrFun h' (0 : Fin 1)
  obtain rfl : b = b' := inj (hb.symm.trans hb')
  obtain rfl : a = a' := inj (ha.symm.trans ha')
  exact Subtype.ext (ha.trans ((congrArg (fun u : M => ComposableArrows.mk₀
    (⟨⟨1⟩, fun _ => u⟩ : MonoidFam M)) (le_antisymm hab hba)).trans hb.symm))

/-- The map `Δ¹ ⊗ Bin ⟶ Δ¹` and an operation give an edge from the end `0` to the end `1`. -/
theorem δ_component {X B : SSet.{0}} (h : Δ[1] ⊗ B ⟶ X) (η : B _⦋0⦌) :
    X.δ 1 (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const η) ≫ h)) =
        (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ h).app _ η ∧
      X.δ 0 (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const η) ≫ h)) =
        (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ h).app _ η := by
  constructor
  · change X.δ 1 (h.app _ ((lift (𝟙 Δ[1]) (const η)).app _ (SSet.yonedaEquiv (𝟙 _)))) = _
    rw [← δ_naturality_apply, ← δ_naturality_apply]
    refine congrArg (fun t => h.app _ t) (Prod.ext ?_ ?_)
    · exact stdSimplex_δ_one_id.trans (InfinityCat.const_app_vertex (X := B) _ η).symm
    · exact InfinityCat.const_app_vertex (X := Δ[1]) η _
  · change X.δ 0 (h.app _ ((lift (𝟙 Δ[1]) (const η)).app _ (SSet.yonedaEquiv (𝟙 _)))) = _
    rw [← δ_naturality_apply, ← δ_naturality_apply]
    refine congrArg (fun t => h.app _ t) (Prod.ext ?_ ?_)
    · exact stdSimplex_δ_zero_id.trans (InfinityCat.const_app_vertex (X := B) _ η).symm
    · exact InfinityCat.const_app_vertex (X := Δ[1]) η _

/-- The value of the objects over one point. -/
theorem obj_injective : Function.Injective (obj : M → _) := fun u v h => by
  have h' : (⟨⟨1⟩, fun _ => u⟩ : MonoidFam M) = ⟨⟨1⟩, fun _ => v⟩ :=
    congrArg (fun s : ComposableArrows (MonoidFam M) 0 => s.obj 0) (congrArg Subtype.val h)
  simp only [MonoidFam.mk.injEq, heq_eq_eq, true_and] at h'
  exact congrFun h' (0 : Fin 1)

/-- The two binary operations are different. -/
theorem mk₁_order_ne : ComposableArrows.mk₁ (order false) ≠ ComposableArrows.mk₁ (order true) := by
  intro h
  obtain ⟨_, _, h⟩ := (mk₁_eq_mk₁_iff _ _).1 h
  have h' : order false = order true := h.trans ((Category.id_comp _).trans (Category.comp_id _))
  have h'' := congrArg (fun f : (⟨2⟩ : OrderedMap) ⟶ ⟨1⟩ => f.fibre (0 : Fin 1)) h'
  simp [order] at h''

/-- An ordered map is the edge of a vertex of the mapping space. -/
theorem exists_homSpace_vertex (φ : (⟨2⟩ : OrderedMap) ⟶ ⟨1⟩) :
    ∃ η : ((nerve OrderedMap).homSpace two one) _⦋0⦌,
      SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const η) ≫ homSpaceCylinder (𝟙 _)) =
        ComposableArrows.mk₁ φ := by
  obtain ⟨k, hk⟩ := exists_homSpaceCylinder_eq (x := two) (y := one)
    (fst Δ[1] (Δ[0] : SSet.{0}) ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge)
    (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_zero _))
    (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_one _))
  refine ⟨SSet.yonedaEquiv k, ?_⟩
  have hc : (Δ[1] ◁ k) ≫ homSpaceCylinder (𝟙 _) = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge :=
    (homSpaceCylinder_comp k (𝟙 _)).symm.trans
      ((congrArg homSpaceCylinder (Category.comp_id k)).trans hk)
  have hl : lift (𝟙 (Δ[1] : SSet.{0})) (const (SSet.yonedaEquiv k)) =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ (Δ[1] ◁ k) := by
    rw [lift_whiskerLeft]
    congr 1
    have h2 : const (X := Δ[1]) (SSet.yonedaEquiv k) =
        const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{0}) _⦋0⦌) ≫ k := by
      rw [const_comp]
      exact congrArg const (congrArg (fun t => k.app (op ⦋0⦌) t)
        (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))
    rw [h2, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (const _)]
  rw [hl, Category.assoc, hc, lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]
  rfl

/-- On an edge of the mapping space the evaluation is the map at its source. -/
theorem homSpaceCylinder_app_source (z : ((nerve OrderedMap).homSpace two one) _⦋1⦌) :
    (homSpaceCylinder (𝟙 ((nerve OrderedMap).homSpace two one))).app (op ⦋1⦌)
        (stdSimplex.objMk₁ 1, z) =
      SSet.yonedaEquiv (lift (𝟙 Δ[1])
        (const (((nerve OrderedMap).homSpace two one).δ 1 z)) ≫ homSpaceCylinder (𝟙 _)) := by
  let Z := (nerve OrderedMap).homSpace two one
  let H : Δ[1] ⊗ Z ⟶ nerve OrderedMap := homSpaceCylinder (𝟙 Z)
  change H.app _ (stdSimplex.objMk₁ 1, z) = _
  have hz : SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const (Z.δ 1 z)) ≫ H) =
      H.app _ (stdSimplex.objMk₁ 1, Z.σ 0 (Z.δ 1 z)) := by
    refine congrArg (fun t => H.app (op ⦋1⦌) t) (Prod.ext ?_ ?_)
    · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
    · change Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _ = Z.map (SimplexCategory.σ 0).op _
      rw [Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]
  have face : ∀ (i : Fin 3), (nerve OrderedMap).δ i (H.app _ (stdSimplex.objMk₁ 1, Z.σ 0 z)) =
      H.app _ ((Δ[1] : SSet.{0}).δ i (stdSimplex.objMk₁ 1), Z.δ i (Z.σ 0 z)) := fun i =>
    app_pair_naturality H (SimplexCategory.δ i).op (stdSimplex.objMk₁ 1) (Z.σ 0 z)
  have d0 : (nerve OrderedMap).δ 0 (H.app _ (stdSimplex.objMk₁ 1, Z.σ 0 z)) =
      (SSet.Edge.id one).edge := by
    rw [face, show (Δ[1] : SSet.{0}).δ 0 (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{0}) _⦋2⦌) =
      stdSimplex.objMk₁ 0 from SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl]
    exact homSpaceCylinder_app_one (𝟙 _) _
  have d1 : (nerve OrderedMap).δ 1 (H.app _ (stdSimplex.objMk₁ 1, Z.σ 0 z)) =
      H.app _ (stdSimplex.objMk₁ 1, z) := by
    rw [face, show (Δ[1] : SSet.{0}).δ 1 (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{0}) _⦋2⦌) =
      stdSimplex.objMk₁ 1 from SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl,
      show Z.δ 1 (Z.σ 0 z) = z from SSet.δ_comp_σ_succ_apply (i := (0 : Fin 2)) z]
  have d2 : (nerve OrderedMap).δ 2 (H.app _ (stdSimplex.objMk₁ 1, Z.σ 0 z)) =
      H.app _ (stdSimplex.objMk₁ 1, Z.σ 0 (Z.δ 1 z)) := by
    rw [face, show (Δ[1] : SSet.{0}).δ 2 (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{0}) _⦋2⦌) =
      stdSimplex.objMk₁ 1 from SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl,
      show Z.δ 2 (Z.σ 0 z) = Z.σ 0 (Z.δ 1 z) from
        SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) z]
  rw [hz, ← d1, ← d2]
  obtain ⟨a, b, c, u, v, ht⟩ :=
    ComposableArrows.mk₂_surjective (H.app _ (stdSimplex.objMk₁ 1, Z.σ 0 z))
  rw [ht, nerve.δ₀_mk₂_eq, SSet.Edge.id_edge, nerve.σ₀_mk₀_eq] at d0
  obtain ⟨hb, hc, hv⟩ := (mk₁_eq_mk₁_iff _ _).1 d0
  subst hb hc
  simp only [eqToHom_refl, Category.comp_id] at hv
  rw [ht, nerve.δ₁_mk₂_eq, nerve.δ₂_mk₂_eq, hv, Category.comp_id]

end CommutingObjectsSanity

end InfinityCat
