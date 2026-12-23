import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.NFinOperad

/-!
# Invertible edges of nerves and of the simplicial subsets of `N(Fin_*)`

An edge of a simplicial set is invertible if it has an inverse in the sense of
`SSet.Edge.InvStruct`. This file identifies the invertible edges of the nerve of a category and of
the simplicial subsets `InfinityCat.NFin.arrows W` of `N(Fin_*)`, and proves the lifting
properties of the inclusions between these subsets that make them isofibrations.

## Main results

* `CategoryTheory.nerve.nonempty_invStruct_iff`: an edge of the nerve of a category is invertible
  exactly when it is the edge of an isomorphism.
* `InfinityCat.NFin.arrows.nonempty_invStruct_of_map`: an edge of `arrows W` is invertible if its
  image in `N(Fin_*)` has an inverse that lies in `W`.
* `InfinityCat.NFin.arrows.exists_invStruct_lift`, `exists_invStruct_lift_homOfLE`: if `W`
  contains the identities and the isomorphisms, the invertible edges of `N(Fin_*)`, or of a larger
  subset `arrows W'`, lift to invertible edges of `arrows W` with a given source.
* `InfinityCat.NFin.arrows.innerFibration_homOfLE`: the inclusion of `arrows W` into a larger
  `arrows W'` is an inner fibration if `W` contains the identities and is closed under
  composition.
* `InfinityCat.FinPtd.fixing`, `InfinityCat.FinPtd.inertOrNull`: two classes of maps closed under
  composition; the first does not contain the isomorphism of `⟨2⟩` that exchanges the two points,
  the second cannot be cancelled along the inert map `⟨1⟩ → ⟨0⟩`.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite

namespace CategoryTheory.nerve

variable {C : Type u} [Category.{v} C]

/-- An edge of the nerve of a category that has an inverse is the edge of an isomorphism. -/
theorem isIso_hom_of_invStruct {x y : ComposableArrows C 0} {e : (nerve C).Edge x y}
    (I : e.InvStruct) : IsIso (ComposableArrows.hom e.edge) := by
  have h : IsIso (homEquiv e) :=
    ⟨homEquiv I.inv, (homEquiv_comp I.homInvId).trans (homEquiv_id x),
      (homEquiv_comp I.invHomId).trans (homEquiv_id y)⟩
  rw [homEquiv_apply] at h
  simpa using h

/-- The edge of an isomorphism has an inverse in the nerve. -/
theorem nonempty_invStruct_edgeMk {a b : C} (φ : a ⟶ b) [IsIso φ] :
    Nonempty (edgeMk φ).InvStruct := by
  obtain ⟨h₁⟩ := (nonempty_compStruct_iff φ (inv φ) (𝟙 a)).2 (IsIso.hom_inv_id φ)
  obtain ⟨h₂⟩ := (nonempty_compStruct_iff (inv φ) φ (𝟙 b)).2 (IsIso.inv_hom_id φ)
  rw [edgeMk_id] at h₁ h₂
  exact ⟨⟨edgeMk (inv φ), h₁, h₂⟩⟩

/-- An edge of the nerve of a category is invertible exactly when it is the edge of an
isomorphism. -/
theorem nonempty_invStruct_iff {x y : ComposableArrows C 0} (e : (nerve C).Edge x y) :
    Nonempty e.InvStruct ↔ IsIso (ComposableArrows.hom e.edge) := by
  refine ⟨fun ⟨I⟩ => isIso_hom_of_invStruct I, fun h => ?_⟩
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨φ, rfl⟩ := edgeMk_surjective e
  have : IsIso φ := h
  exact nonempty_invStruct_edgeMk φ

end CategoryTheory.nerve

namespace InfinityCat

/-! ### Lifting against a map followed by a monomorphism -/

/-- If `F ≫ G` is an inner fibration and `G` is a monomorphism, then `F` is an inner fibration. -/
theorem innerFibration_of_comp_mono {X Y Z : SSet.{u}} (F : X ⟶ Y) (G : Y ⟶ Z) [Mono G]
    [InnerFibration (F ≫ G)] : InnerFibration F := by
  refine ⟨fun A B i hi => ⟨fun {σ τ} sq => ?_⟩⟩
  have := mem_innerFibrations (F ≫ G) i hi
  have sq' : CommSq σ i (F ≫ G) (τ ≫ G) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  exact ⟨⟨{ l := sq'.lift
            fac_left := sq'.fac_left
            fac_right := by
              rw [← cancel_mono G, Category.assoc]
              exact sq'.fac_right }⟩⟩

/-! ### The parity functor to the free-living isomorphism -/

/-- The parity functor from the ordered set of natural numbers to the free-living isomorphism:
even numbers go to its source and odd numbers to its target. -/
def parity : ℕ ⥤ WalkingIso.{0} := Codiscrete.functor fun n => ULift.up n.bodd

/-- Every edge of the nerve of the free-living isomorphism whose source is the image of a
vertex `x` of the nerve of the natural numbers is the image of an edge with source `x`. -/
theorem exists_lift_nerveMap_parity (x : (nerve ℕ) _⦋0⦌) (y : coherentIso.{0} _⦋0⦌)
    (f : Edge ((nerveMap parity).app _ x) y) :
    ∃ (x' : (nerve ℕ) _⦋0⦌) (e : Edge x x'), (nerveMap parity).app _ e.edge = f.edge := by
  obtain ⟨m, hm, hy⟩ : ∃ m : ℕ, x.obj 0 ≤ m ∧ parity.obj m = y.obj 0 := by
    by_cases h : parity.obj (x.obj 0) = y.obj 0
    · exact ⟨_, le_rfl, h⟩
    · refine ⟨x.obj 0 + 1, Nat.le_succ _, WalkingIso.equivBool.injective ?_⟩
      have h' : WalkingIso.equivBool (parity.obj (x.obj 0)) ≠ WalkingIso.equivBool (y.obj 0) :=
        fun hh => h (WalkingIso.equivBool.injective hh)
      change (x.obj 0 + 1).bodd = _
      change (x.obj 0).bodd ≠ _ at h'
      rw [Nat.bodd_succ]
      cases hb : (x.obj 0).bodd <;> cases hc : WalkingIso.equivBool (y.obj 0) <;> simp_all
  have h₀ : parity.obj (x.obj 0) = f.edge.obj 0 :=
    (congrArg (fun s : ComposableArrows WalkingIso.{0} 0 => s.obj 0) f.src_eq).symm
  have h₁ : y.obj 0 = f.edge.obj 1 :=
    (congrArg (fun s : ComposableArrows WalkingIso.{0} 0 => s.obj 0) f.tgt_eq).symm
  refine ⟨_, Edge.mk (ComposableArrows.mk₁ (homOfLE hm)) (ComposableArrows.ext₀ rfl) rfl,
    nerve.ext_of_isThin (funext fun i => ?_)⟩
  fin_cases i
  · exact h₀
  · exact hy.trans h₁

/-- The invertible edge of the nerve of the free-living isomorphism is not the image of an
invertible edge of the nerve of the natural numbers with source `0`: the invertible edges of the
nerve of an ordered set have equal ends. -/
theorem not_exists_invStruct_lift_parity :
    ¬ ∃ (x' : (nerve ℕ) _⦋0⦌) (e : Edge (ComposableArrows.mk₀ (0 : ℕ)) x'),
      Nonempty e.InvStruct ∧ (nerveMap parity).app _ e.edge = coherentIso.hom.{0}.edge := by
  rintro ⟨x', e, ⟨I⟩, h⟩
  have hi : IsIso (ComposableArrows.hom e.edge) := nerve.isIso_hom_of_invStruct I
  have heq : e.edge.obj 0 = e.edge.obj 1 :=
    le_antisymm (leOfHom (ComposableArrows.hom e.edge))
      (leOfHom (inv (ComposableArrows.hom e.edge)))
  have h₀ : parity.obj (e.edge.obj 0) = WalkingIso.zero :=
    congrArg (fun s : ComposableArrows WalkingIso.{0} 1 => s.obj 0) h
  have h₁ : parity.obj (e.edge.obj 1) = WalkingIso.one :=
    congrArg (fun s : ComposableArrows WalkingIso.{0} 1 => s.obj 1) h
  rw [heq, h₁] at h₀
  exact Bool.noConfusion (congrArg WalkingIso.equivBool h₀)

namespace FinPtd

/-! ### Two classes of maps closed under composition -/

/-- The maps that keep every point in place: `f i` is the point of the target with the same
number as `i`. They contain the identities and are closed under composition, but the only
isomorphisms among them are identities. -/
def fixing : MorphismProperty FinPtd.{u} := fun a b f =>
  ∀ i : Fin a.card, ∃ j : Fin b.card, f i = some j ∧ j.val = i.val

/-- Identities keep every point in place. -/
theorem fixing_id (a : FinPtd.{u}) : fixing (𝟙 a) := fun i => ⟨i, rfl, rfl⟩

/-- The maps that keep every point in place are closed under composition. -/
theorem fixing_comp {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c) (hf : fixing f)
    (hg : fixing g) : fixing (f ≫ g) := fun i => by
  obtain ⟨j, hj, hji⟩ := hf i
  obtain ⟨k, hk, hkj⟩ := hg j
  refine ⟨k, ?_, hkj.trans hji⟩
  change (f i).bind g = some k
  rw [hj]
  exact hk

/-- The map of `⟨2⟩` that exchanges the two points other than the base point. -/
def swap : FinPtd.of.{u} 2 ⟶ FinPtd.of 2 := fun i => some (Fin.rev i)

/-- The exchange of the two points is its own inverse. -/
theorem swap_comp_swap : swap.{u} ≫ swap = 𝟙 _ := by
  funext i
  change (some (Fin.rev i)).bind swap = some i
  exact congrArg some (Fin.rev_rev i)

/-- The exchange of the two points is an isomorphism. -/
instance isIso_swap : IsIso swap.{u} := ⟨swap, swap_comp_swap, swap_comp_swap⟩

/-- The exchange of the two points does not keep the points in place. -/
theorem not_fixing_swap : ¬ fixing swap.{u} := fun h => by
  obtain ⟨j, hj, hj0⟩ := h 0
  obtain rfl : Fin.rev (0 : Fin 2) = j := Option.some_injective _ hj
  exact absurd hj0 (by decide)

/-- Isomorphisms are inert. -/
theorem IsInert.of_isIso {a b : FinPtd.{u}} (f : a ⟶ b) [IsIso f] : IsInert f := fun j => by
  have h₁ : ∀ j, ((inv f) j).bind f = some j := fun j => congrFun (IsIso.inv_hom_id f) j
  have h₂ : ∀ i, (f i).bind (inv f) = some i := fun i => congrFun (IsIso.hom_inv_id f) i
  have hj := h₁ j
  cases hi : (inv f) j with
  | none => rw [hi] at hj; exact absurd hj (by simp)
  | some i =>
    rw [hi] at hj
    refine ⟨i, hj, fun i' hi' => ?_⟩
    have h := h₂ i'
    rw [hi'] at h
    exact Option.some_injective _ (h.symm.trans hi)

/-- The inert maps together with the maps out of a set with at least one point other than the
base point that send every point to the base point. This class contains the identities and is
closed under composition, but it cannot be cancelled along the inert map `⟨1⟩ → ⟨0⟩`: the
composite `⟨1⟩ → ⟨0⟩ → ⟨1⟩` is in the class and the map `⟨0⟩ → ⟨1⟩` is not. -/
def inertOrNull : MorphismProperty FinPtd.{u} := fun a _ f =>
  IsInert f ∨ (a.card ≠ 0 ∧ ∀ i, f i = none)

/-- The class `inertOrNull` is closed under composition. -/
theorem inertOrNull_comp {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c) (hf : inertOrNull f)
    (hg : inertOrNull g) : inertOrNull (f ≫ g) := by
  rcases hf with hf | ⟨ha, hf⟩
  · rcases hg with hg | ⟨hb, hg⟩
    · exact Or.inl (hf.comp hg)
    · refine Or.inr ⟨fun ha => ?_, fun i => ?_⟩
      · obtain ⟨i, -, -⟩ := hf ⟨0, Nat.pos_of_ne_zero hb⟩
        exact absurd (ha ▸ i.isLt : i.val < 0) (Nat.not_lt_zero _)
      · change (f i).bind g = none
        cases f i with
        | none => rfl
        | some j => exact hg j
  · refine Or.inr ⟨ha, fun i => ?_⟩
    change (f i).bind g = none
    rw [hf i]
    rfl

/-- The class `inertOrNull` cannot be cancelled along the inert map `⟨1⟩ → ⟨0⟩`. -/
theorem not_inertOrNull_cancel_toZero :
    ¬ ∀ {c : FinPtd.{u}} (h : FinPtd.of 0 ⟶ c), inertOrNull (toZero ≫ h) → inertOrNull h :=
  fun H => by
  rcases H (c := FinPtd.of 1) (fun i => i.elim0) (Or.inr ⟨by decide, fun _ => rfl⟩) with h | h
  · obtain ⟨i, -, -⟩ := h 0
    exact i.elim0
  · exact absurd rfl h.1

end FinPtd

namespace NFin.arrows

variable {W W' : MorphismProperty FinPtd.{u}}

/-! ### Invertible edges of the simplicial subset of a class of maps -/

/-- A `2`-simplex of `N(Fin_*)` whose three faces lie in the simplicial subset of `W` lies in
it, if `W` contains the identities. -/
theorem mem_two_of_faces (hid : ∀ a : FinPtd.{u}, W (𝟙 a)) (s : NFin.{u} _⦋2⦌)
    (h₂ : NFin.{u}.δ 2 s ∈ (arrows W).obj (op ⦋1⦌))
    (h₀ : NFin.{u}.δ 0 s ∈ (arrows W).obj (op ⦋1⦌))
    (h₁ : NFin.{u}.δ 1 s ∈ (arrows W).obj (op ⦋1⦌)) : s ∈ (arrows W).obj (op ⦋2⦌) :=
  (mem_iff W s).2 (arrowsSubcomplex.mem_two (inverseImage_id hid) (h₂ 0 1 (by decide))
    (h₀ 0 1 (by decide)) (h₁ 0 1 (by decide)))

/-- An edge of the simplicial subset of `W` is invertible there as soon as its image in
`N(Fin_*)` has an inverse whose map lies in `W`, if `W` contains the identities. -/
theorem nonempty_invStruct_of_map (hid : ∀ a : FinPtd.{u}, W (𝟙 a))
    {x y : (arrows W : SSet.{u}) _⦋0⦌} (e : Edge x y) (I : (e.map (arrows W).ι).InvStruct)
    (hI : W (ComposableArrows.hom I.inv.edge)) : Nonempty e.InvStruct := by
  have hinv : I.inv.edge ∈ (arrows W).obj (op ⦋1⦌) := (mem_one_iff hid _).2 hI
  have hdeg : ∀ v : (arrows W : SSet.{u}) _⦋0⦌, NFin.{u}.σ 0 v.1 ∈ (arrows W).obj (op ⦋1⦌) :=
    fun v => ((arrows W : SSet.{u}).σ 0 v).2
  have m₁ : I.homInvId.simplex ∈ (arrows W).obj (op ⦋2⦌) :=
    mem_two_of_faces hid _ (I.homInvId.d₂ ▸ e.edge.2) (I.homInvId.d₀ ▸ hinv)
      (I.homInvId.d₁ ▸ hdeg x)
  have m₂ : I.invHomId.simplex ∈ (arrows W).obj (op ⦋2⦌) :=
    mem_two_of_faces hid _ (I.invHomId.d₂ ▸ hinv) (I.invHomId.d₀ ▸ e.edge.2)
      (I.invHomId.d₁ ▸ hdeg y)
  exact ⟨{ inv := Edge.mk ⟨I.inv.edge, hinv⟩ (Subtype.ext I.inv.src_eq) (Subtype.ext I.inv.tgt_eq)
           homInvId := Edge.CompStruct.mk ⟨I.homInvId.simplex, m₁⟩ (Subtype.ext I.homInvId.d₂)
             (Subtype.ext I.homInvId.d₀) (Subtype.ext I.homInvId.d₁)
           invHomId := Edge.CompStruct.mk ⟨I.invHomId.simplex, m₂⟩ (Subtype.ext I.invHomId.d₂)
             (Subtype.ext I.invHomId.d₀) (Subtype.ext I.invHomId.d₁) }⟩

/-- If `W` contains the identities and the isomorphisms, every invertible edge of `N(Fin_*)`
whose source is a vertex `x` of the simplicial subset of `W` is an invertible edge of that
subset with source `x`. -/
theorem exists_invStruct_lift (hid : ∀ a : FinPtd.{u}, W (𝟙 a))
    (hiso : ∀ {a b : FinPtd.{u}} (f : a ⟶ b), IsIso f → W f)
    (x : (arrows W : SSet.{u}) _⦋0⦌) {y : NFin.{u} _⦋0⦌} (f : Edge ((arrows W).ι.app _ x) y)
    (I : f.InvStruct) :
    ∃ (x' : (arrows W : SSet.{u}) _⦋0⦌) (e : Edge x x'),
      Nonempty e.InvStruct ∧ (arrows W).ι.app _ e.edge = f.edge := by
  have hf : IsIso (ComposableArrows.hom f.edge) := nerve.isIso_hom_of_invStruct I
  have hg : IsIso (ComposableArrows.hom I.inv.edge) :=
    nerve.isIso_hom_of_invStruct (Edge.InvStruct.invStructInv I)
  let e : Edge x (⟨y, vertex_mem hid y⟩ : (arrows W : SSet.{u}) _⦋0⦌) :=
    Edge.mk ⟨f.edge, (mem_one_iff hid _).2 (hiso _ hf)⟩ (Subtype.ext f.src_eq)
      (Subtype.ext f.tgt_eq)
  exact ⟨_, e, nonempty_invStruct_of_map hid e (I.ofEq rfl) (hiso _ hg), rfl⟩

/-- If `W` contains the identities and the isomorphisms, every invertible edge of a larger
simplicial subset whose source is a vertex `x` of the simplicial subset of `W` is the image of
an invertible edge of that subset with source `x`. -/
theorem exists_invStruct_lift_homOfLE (hid : ∀ a : FinPtd.{u}, W (𝟙 a))
    (hiso : ∀ {a b : FinPtd.{u}} (f : a ⟶ b), IsIso f → W f) (hle : arrows W ≤ arrows W')
    (x : (arrows W : SSet.{u}) _⦋0⦌) {y : (arrows W' : SSet.{u}) _⦋0⦌}
    (f : Edge ((Subcomplex.homOfLE hle).app _ x) y) (I : f.InvStruct) :
    ∃ (x' : (arrows W : SSet.{u}) _⦋0⦌) (e : Edge x x'),
      Nonempty e.InvStruct ∧ (Subcomplex.homOfLE hle).app _ e.edge = f.edge := by
  obtain ⟨x', e, he, h⟩ := exists_invStruct_lift hid hiso x
    (y := (arrows W').ι.app _ y) (f.map (arrows W').ι) (I.map (arrows W').ι)
  exact ⟨x', e, he, Subtype.ext h⟩

/-- The inclusion of the simplicial subset of `W` into a larger simplicial subset is an inner
fibration, if `W` contains the identities and is closed under composition. -/
theorem innerFibration_homOfLE (hid : ∀ a : FinPtd.{u}, W (𝟙 a))
    (hcomp : ∀ {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g))
    (hle : arrows W ≤ arrows W') : InnerFibration (Subcomplex.homOfLE hle) := by
  have : Quasicategory (arrows W : SSet.{u}) := (quasicategory_iff hid).2 hcomp
  have : InnerFibration (Subcomplex.homOfLE hle ≫ (arrows W').ι) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u}) _
  exact innerFibration_of_comp_mono (Subcomplex.homOfLE hle) (arrows W').ι

/-- The edge of the inert map `⟨1⟩ → ⟨0⟩` in the simplicial subset of the class `inertOrNull` is
not coCartesian over `N(Fin_*)`. -/
theorem not_isCoCartesianEdge_inertOrNull
    (e : (arrows FinPtd.inertOrNull.{u} : SSet.{u}) _⦋1⦌)
    (he : e.1 = ComposableArrows.mk₁ FinPtd.toZero.{u}) :
    ¬ IsCoCartesianEdge (arrows FinPtd.inertOrNull.{u}).ι e := fun hc =>
  FinPtd.not_inertOrNull_cancel_toZero fun h hgh =>
    cancel_of_isCoCartesianEdge (fun a => Or.inl (FinPtd.IsInert.id a)) _ e he hc h hgh

end NFin.arrows

end InfinityCat
