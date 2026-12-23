/-
Descent for the discs of a surface and Weiss codescent.
-/
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.InteriorEquivalence
import Canon.Lemmas.Links2.Proofs.WeissCodescent.DiskDescent

/-!
# Descent along the discs of a surface is Weiss codescent

The proofs on the excision of factorization homology ask that the value of a functor at a surface,
and at each of its open subsets, be the colimit of its values at the discs in the members of a
family of open subsets with a member around each finite set of points.  For surfaces with boundary
only the points off the boundary count.  Officially this is
`Published2.WeissCodescent.HasWeissCodescent`.

## Main results

* `Published2.Links.WeissCodescent.hasDiscDescent_iff`: if only the points of an open set `W` count
  and the discs lie in `W`, then descent is Weiss codescent on the open subsets of `W`, together
  with the invariance of the values under the passage from an open set to its part in `W`.
* `Published2.Links.WeissCodescent.hasDiscDescent_univ_iff`: if all points count, then descent is
  Weiss codescent.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge Published2.WeissBasis
open Published2.WeissCodescent

noncomputable section

namespace Published2.Links.WeissCodescent

variable {s : Bool} {M : Surface.{u} s}

section Inclusion

/-- A surjective embedding of surfaces is an isomorphism. -/
theorem isIso_of_surjective {N M : Surface.{u} s} (j : N ⟶ M)
    (h : Function.Surjective (Surface.Hom.toContinuousMap j)) : IsIso j := by
  obtain ⟨g, hg⟩ := Surface.exists_comp_eq_of_range_subset j (𝟙 M) (by
    rw [h.range_eq]
    exact Set.subset_univ _)
  exact ⟨g, (Surface.isEmbedding_comp j N).injective (by simp [hg]), hg⟩

/-- A surface as a family with one member. -/
def singleFunctor : Surface.{u} s ⥤
    OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) where
  obj := OperadicNerve.Fam.singleObj _ _
  map j := ⟨fun _ => Sum.inr ⟨0, j⟩, fun _ _ g hg => by
      obtain ⟨rfl, hg'⟩ := Sigma.mk.inj (Sum.inr.inj hg)
      obtain rfl := eq_of_heq hg'
      exact (Surface.Hom.isEmbedding _).1,
    fun i i' _ _ _ hii' _ _ => absurd (Subsingleton.elim i i') hii'⟩
  map_id a := Subtype.ext (funext fun i => by
    obtain rfl := Subsingleton.elim i 0
    rfl)
  map_comp f g := rfl

/-- Embeddings keep the one member. -/
theorem singleFunctor_comp_indexFunctor {N N' : Surface.{u} s} (j : N ⟶ N') :
    (OperadicNerve.Fam.indexFunctor (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)).map
      (singleFunctor.map j) = 𝟙 (FinPtd.of.{u + 1} 1) :=
  funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- Surfaces as objects of the ∞-category of surfaces. -/
def single : nerve (Surface.{u} s) ⟶ (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (nerveMap singleFunctor ≫ Mfld2Op.ofNerve s) <| range_le_fibre _ _ _ <| by
    ext d c
    refine (Mfld2Op.proj_ofNerve s d _).trans ?_
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq
      ((singleFunctor_comp_indexFunctor
        ((show ComposableArrows (Surface.{u} s) d.unop.len from c).map f)).trans rfl)

variable {Y : SSet.{u + 1}} (G : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ Y)

/-- An inclusion of open subsets onto the larger one becomes invertible. -/
theorem isInvertibleEdge_opensValues [Quasicategory Y] {a b : M.OpensOver} (h : a ≤ b)
    (hab : Function.Surjective (Surface.Hom.toContinuousMap (M.opensHom h))) :
    IsInvertibleEdge ((elementEdge h).map (opensValues G M)) := by
  have := isIso_of_surjective _ hab
  obtain ⟨I⟩ := isEquivalenceEdge_edgeMk (M.opensHom h)
  rw [isInvertibleEdge_iff_isEquivalenceEdge]
  refine isEquivalenceEdge_of_edge_eq (e := ((nerve.edgeMk (M.opensHom h)).map single).map G) ?_
    ⟨(I.map single).map G⟩
  refine congrArg (G.app _) (Subtype.ext (congrArg ((Mfld2Op.ofNerve s).app _) ?_))
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end Inclusion

variable (W : Opens M)

/-- The open subsets of a surface inside `W`. -/
abbrev OpensIn : Type (u + 1) := ULift.{u + 1} {U : Opens M // U ≤ W}

/-- The open subsets of a surface inside `W` are open subsets of the surface. -/
def opensIn : OpensIn W ↪o Opens M where
  toFun U := U.down.1
  inj' := fun _ _ h => ULift.ext _ _ (Subtype.ext h)
  map_rel_iff' := Iff.rfl

/-- The open subsets of a surface inside `W`, among the open subsets followed by the surface. -/
def toOver : OpensIn W ↪o M.OpensOver where
  toFun U := (ULift.up U.down.1 : ULift.{u + 1} (Opens M))
  inj' := fun _ _ h => ULift.ext _ _ (Subtype.ext (congrArg ULift.down (WithTop.coe_injective h)))
  map_rel_iff' := WithTop.coe_le_coe

/-- The part inside `W` of an open subset, or of the surface. -/
def inside (a : M.OpensOver) : OpensIn W :=
  match a with
  | some U => ⟨U.down ⊓ W, inf_le_right⟩
  | none => ⟨W, le_rfl⟩

/-- The part inside `W` lies below the element. -/
theorem inside_le (a : M.OpensOver) : toOver W (inside W a) ≤ a :=
  match a with
  | some _ => WithTop.coe_le_coe.2 (inf_le_left (α := Opens M))
  | none => le_top

variable {W}

/-- The points of the part inside `W`. -/
theorem mem_inside {a : M.OpensOver} {x : M} : x ∈ (inside W a).down.1 ↔
    (∀ U : Opens M, a = (ULift.up U : ULift.{u + 1} (Opens M)) → x ∈ U) ∧ x ∈ W :=
  match a with
  | some _ => and_congr_left fun _ => ⟨fun h _ e => by cases e; exact h, fun h => h _ rfl⟩
  | none => (and_iff_right nofun).symm

/-- The discs in the members of a family of open subsets, in the two notations. -/
theorem mem_discOpensIn_iff {P : Opens M → Prop} (hP : ∀ V, P V → V ≤ W) {𝒰 : Set (Opens M)}
    {𝒱 : Set (Set M)}
    (h : ∀ V : Opens M, V ≤ W → ((∃ U ∈ 𝒰, V ≤ U) ↔ ∃ V' ∈ 𝒱, (V : Set M) ⊆ V')) (x : M.OpensOver) :
    x ∈ discOpensIn P 𝒰 ↔ ∃ b : OpensIn W, (b ∈ ({U | P U.down.1} : Set (OpensIn W)) ∧
      ∃ V ∈ 𝒱, (opensIn W b : Set M) ⊆ V) ∧ toOver W b = x := by
  constructor
  · rintro ⟨V, rfl, hV, hU⟩
    exact ⟨⟨V, hP V hV⟩, ⟨hV, (h V (hP V hV)).1 hU⟩, rfl⟩
  · rintro ⟨⟨V, hVW⟩, ⟨hV, hU⟩, rfl⟩
    exact ⟨V, rfl, hV, (h V hVW).2 hU⟩

variable {Y : SSet.{u + 1}} (G : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ Y)

variable (W) in
/-- The values of a functor on surfaces at the open subsets inside `W`. -/
abbrev valuesIn : nerve (OpensIn W) ⟶ Y :=
  nerveMap (toOver W).monotone.functor ≫ opensValues G M

/-- **Descent along discs.**  Let `W` be an open subset of a surface, and let the discs be any open
subsets of `W`.  A functor on surfaces with values in an ∞-category has descent along the discs for
the points of `W`, in the sense of the proofs, if and only if its values at the open subsets of `W`
officially have Weiss codescent along the discs and it inverts the inclusion of `U ∩ W` in `U`, for
each open subset `U` and for the surface itself. -/
theorem hasDiscDescent_iff [Quasicategory Y] {P : Opens M → Prop} (hP : ∀ V, P V → V ≤ W) :
    HasDiscDescent G M P W ↔
      HasWeissCodescent (opensIn W) {U | P U.down.1} (valuesIn W G) ∧
        ∀ a, IsInvertibleEdge ((elementEdge (inside_le W a)).map (opensValues G M)) := by
  have key (U : OpensIn W) (𝒰 : Set (Opens M)) (𝒱 : Set (Set M))
      (h : ∀ V : Opens M, V ≤ W → ((∃ U ∈ 𝒰, V ≤ U) ↔ ∃ V' ∈ 𝒱, (V : Set M) ⊆ V')) (hu) (hx) :=
    isColimitCocone_nerveCocone_iff (toOver W) (mem_discOpensIn_iff hP h) (u := U) hu hx
      (opensValues G M)
  constructor
  · refine fun H => ⟨fun U 𝒱 hV => ?_, fun a => ?_⟩
    · let 𝒰 : Set (Opens M) := fun V => (V : Set M) ∈ 𝒱
      have h2 := H (toOver W U) 𝒰 (fun V hV' => WithTop.coe_le_coe.2 (hV.1 V hV').2)
        fun S hS hSW hmem => by
          obtain ⟨V, hV', hSV⟩ := hV.2 S hS fun x hx => hmem x hx U.down.1 rfl
          exact ⟨⟨V, (hV.1 V hV').1⟩, hV', hSV⟩
      refine (key U 𝒰 𝒱 (fun V _ => ⟨fun ⟨V', h, h'⟩ => ⟨V', h, h'⟩, fun ⟨V', h, h'⟩ =>
        ⟨⟨V', (hV.1 V' h).1⟩, h, h'⟩⟩) _ _).2 h2
    · rw [isInvertibleEdge_iff_isEquivalenceEdge]
      have hx (t : discOpensIn P {(inside W a).down.1}) : t.1 ≤ toOver W (inside W a) := by
        obtain ⟨_, V, rfl, -, U, rfl, hVU⟩ := t
        exact WithTop.coe_le_coe.2 hVU
      refine isEquivalenceEdge_of_coneChain (partIncl _) (partIncl _) hx
        (fun t => (hx t).trans (inside_le W a)) (fun _ => le_rfl) (inside_le W a)
        (opensValues G M) (H _ _ ?_ ?_) (H _ _ ?_ ?_) fun t => ?_
      · rintro _ rfl
        exact le_rfl
      · exact fun S _ _ hmem => ⟨_, rfl, fun x hx => hmem x hx _ rfl⟩
      · rintro _ rfl
        exact inside_le W a
      · exact fun S _ hSW hmem => ⟨_, rfl, fun x hx => mem_inside.2 ⟨hmem x hx, hSW hx⟩⟩
      · refine isEquivalenceEdge_of_edge_eq
          (e := (Edge.id (elementVertex t.1)).map (opensValues G M))
          (congrArg ((opensValues G M).app _) (chain_ext fun i => ?_))
          ⟨(Edge.InvStruct.invStructId (elementVertex t.1)).map (opensValues G M)⟩
        fin_cases i <;> rfl
  · rintro ⟨H, Hi⟩ a 𝒰 hle hS
    have ha (V : Opens M) (hV : V ∈ 𝒰) : V ⊓ W ≤ (inside W a).down.1 := fun x hx =>
      mem_inside.2 ⟨fun U e =>
        (WithTop.coe_le_coe.1 (e ▸ hle V hV) : ULift.up V ≤ ULift.up U) hx.1, hx.2⟩
    let 𝒱 : Set (Set M) := (fun V : Opens M => ((V ⊓ W : Opens M) : Set M)) '' 𝒰
    have hV : IsWeissCover 𝒱 (opensIn W (inside W a) : Set M) := by
      refine ⟨?_, fun S hf hSU => ?_⟩
      · rintro _ ⟨V, hV, rfl⟩
        exact ⟨(V ⊓ W).isOpen, ha V hV⟩
      · obtain ⟨V, hV, hSV⟩ := hS S hf (fun x hx => (mem_inside.1 (hSU hx)).2)
          fun x hx => (mem_inside.1 (hSU hx)).1
        exact ⟨_, ⟨V, hV, rfl⟩, fun x hx => ⟨hSV hx, (mem_inside.1 (hSU hx)).2⟩⟩
    have hx (t : discOpensIn P 𝒰) : t.1 ≤ toOver W (inside W a) := by
      obtain ⟨_, V, rfl, hP', U, hU, hVU⟩ := t
      exact WithTop.coe_le_coe.2 ((le_inf hVU (hP V hP')).trans (ha U hU))
    refine (isColimitCylinder_coneChain_iff (partIncl (discOpensIn P 𝒰)) hx _ (inside_le W a)
      (opensValues G M) ((isInvertibleEdge_iff_isEquivalenceEdge _).1 (Hi a))).1
      ((key _ 𝒰 𝒱 (fun V hVW => ⟨?_, ?_⟩) _ hx).1 (H (inside W a) 𝒱 hV))
    · rintro ⟨U, hU, h⟩
      exact ⟨_, ⟨U, hU, rfl⟩, le_inf h hVW⟩
    · rintro ⟨_, ⟨U, hU, rfl⟩, h⟩
      exact ⟨U, hU, h.trans inf_le_left⟩

/-- **Descent along discs, for all points.**  If all points of the surface count, then descent along
the discs, in the sense of the proofs, is officially Weiss codescent along the discs. -/
theorem hasDiscDescent_univ_iff [Quasicategory Y] (P : Opens M → Prop) :
    HasDiscDescent G M P Set.univ ↔
      HasWeissCodescent (opensIn ⊤) {U | P U.down.1} (valuesIn (⊤ : Opens M) G) := by
  refine (hasDiscDescent_iff (W := ⊤) G fun _ _ => le_top).trans (and_iff_left fun a =>
    isInvertibleEdge_opensValues G (inside_le ⊤ a) ?_)
  match a with
  | some U => exact fun x => ⟨⟨x.1, x.2, trivial⟩, Surface.toContinuousMap_homOfLE M _ _⟩
  | none => exact fun x => ⟨⟨x, trivial⟩, Surface.toContinuousMap_ofRestrict M _ _⟩

end Published2.Links.WeissCodescent
