import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.LocalObjects.UniversalArrow
import Canon.Lemmas.InfinityCat.PrRLimits.OrthHom

/-!
# Invertible edges are orthogonal to slices

An edge `f : x ⟶ y` of a quasicategory determines two restrictions of the cocones with vertex `z`
under `f`, to `x` and to `y`.  The second is a weak equivalence, and so the first gives a map of
homotopy classes from the cocones under `x` to those under `y`.  A triangle composes these maps,
so an invertible edge makes the first restriction a weak equivalence: it is orthogonal at its
source to all fat slices.

## Main results

* `InfinityCat.LiftsHomotopiesFromOne.isOrth_const_last`: last vertices of simplices.
* `InfinityCat.endRestrict`: the two restrictions.
* `InfinityCat.isOrth_of_invStruct`, `InfinityCat.isOrth_of_isInvertibleEdge`: the theorem.
* `InfinityCat.isInvertibleEdge_of_isOrth`: an edge orthogonal to all fat slices is invertible.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat (HomotopyClass)

namespace InfinityCat

variable {R C : SSet.{u}} {π : R ⟶ C}

/-- The last vertex of a simplex is orthogonal to a map that lifts homotopies from the end `1`. -/
theorem LiftsHomotopiesFromOne.isOrth_const_last (hπ : LiftsHomotopiesFromOne π) (n : ℕ)
    (p : Δ[n] ⟶ C) :
    IsOrth π p (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ Δ[n]) := by
  let f : Δ[0] ⟶ (Δ[n] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))
  have hf : f ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have : Mono f := mono_of_mono_fac hf
  have hlast : ∀ d (x : (Δ[0] : SSet.{u}).obj d) l,
      stdSimplex.asOrderHom (f.app d x) l = Fin.last n := fun d x l => rfl
  have h : IsOrth π p (Subcomplex.range f).ι := by
    refine hπ.isOrth_of_deformation _ p (deformToLast n) (ι₀_deformToLast n) ?_ ?_
    · rintro d _ t ⟨x, rfl⟩
      refine ⟨x, SSet.stdSimplex.ext _ _ fun l => ?_⟩
      change _ = if stdSimplex.asOrderHom t l = 0 then stdSimplex.asOrderHom (f.app d x) l
        else Fin.last n
      rw [hlast, ite_self]
      exact hlast d x l
    · intro d y
      exact ⟨(stdSimplex.isTerminalObj₀.from Δ[n]).app d y, (deformToLast_app_one n d y).symm ▸
        SSet.stdSimplex.ext _ _ fun _ => rfl⟩
  have h' := h.iso_comp (asIso (Subcomplex.toRange f))
  rwa [asIso_hom, Subcomplex.toRange_ι] at h'

variable [Quasicategory C] {x y w z : C _⦋0⦌}

/-- The restriction of the cocones under an edge to one of its ends. -/
noncomputable def endRestrict (z : C _⦋0⦌) {e : Δ[1] ⟶ C} (i : Fin 2) {v : C _⦋0⦌}
    (hv : e.app _ (stdSimplex.obj₀Equiv.symm i) = v) :
    sliceOver (SSet.const z : Δ[0] ⟶ C) e ⟶
      sliceOver (SSet.const z : Δ[0] ⟶ C) (SSet.const v : Δ[0] ⟶ C) :=
  sliceOver.restrict _ (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1])
    (by rw [const_comp, hv])

omit [Quasicategory C] in
/-- Two restrictions of cocones compose. -/
theorem sliceOver_restrict_restrict {A B W : SSet.{u}} {q : W ⟶ C} {q' : B ⟶ C} {q'' : A ⟶ C}
    (j : B ⟶ W) (i : A ⟶ B) (h : j ≫ q = q') (h' : i ≫ q' = q'') :
    sliceOver.restrict (SSet.const z : Δ[0] ⟶ C) j h ≫ sliceOver.restrict _ i h' =
      sliceOver.restrict _ (i ≫ j) (by rw [Category.assoc, h, h']) := by
  obtain ⟨G, G₀, G₁, hG⟩ := sliceOver.exists_hom_eq
    (𝟙 (sliceOver (SSet.const z : Δ[0] ⟶ C) q))
  refine (Category.id_comp _).symm.trans (Eq.trans ?_ (Category.id_comp _))
  rw [← hG, ← Category.assoc, sliceOver.hom_restrict, sliceOver.hom_restrict,
    sliceOver.hom_restrict]
  congr 1

/-- An edge is orthogonal at its source to the fat slice over `z` exactly when restriction to the
source is a weak equivalence. -/
theorem isOrth_iff_isWeakEquivalence_endRestrict {e : Δ[1] ⟶ C}
    (hx : e.app _ (stdSimplex.obj₀Equiv.symm 0) = x) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)) e
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ↔
      HigherCat.IsWeakEquivalence (endRestrict z 0 hx) := by
  refine ⟨fun h => isWeakEquivalence_restrict_of_isOrth z e _ _ h, fun h => ?_⟩
  let v₀ : Δ[0] ⟶ (Δ[1] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have : Mono v₀ := mono_of_mono_fac
    (stdSimplex.isTerminalObj₀.hom_ext (v₀ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _))
  have hq : v₀ ≫ e = SSet.const x := by rw [const_comp, hx]
  refine (isOrth_iff_hasLiftingProperty_restrict z e v₀).2 fun n => ?_
  have := kanComplex_sliceOver_point z (v₀ ≫ e)
  have := (sliceOver.leftFibrations_restrict (π := (SSet.const z : Δ[0] ⟶ C)) v₀
    (q := e) (q' := v₀ ≫ e) rfl).fibration_of_kanComplex
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence ?_
    _ (MorphismProperty.monomorphisms.infer_property _)
  have key : ∀ (q' : Δ[0] ⟶ C) (hq' : v₀ ≫ e = q'), SSet.const x = q' →
      HigherCat.IsWeakEquivalence (sliceOver.restrict (SSet.const z : Δ[0] ⟶ C) v₀ hq') := by
    rintro _ hq' rfl
    exact h
  exact key _ rfl hq.symm

/-- Restriction to the target of an edge is a weak equivalence. -/
theorem isWeakEquivalence_endRestrict_one {e : Δ[1] ⟶ C}
    (hy : e.app _ (stdSimplex.obj₀Equiv.symm 1) = y) :
    HigherCat.IsWeakEquivalence (endRestrict z 1 hy) :=
  isWeakEquivalence_restrict_of_isOrth z e _ _
    ((LiftsHomotopiesFromOne.altSliceOver_forget z).isOrth_const_one _)

/-- The maps of homotopy classes given by the edges of a triangle compose. -/
theorem precomp_endRestrict_triangle {f : Edge x y} {g : Edge y w} {h : Edge x w}
    (σ : Edge.CompStruct f g h) (W : SSet.{u}) [KanComplex W]
    (hf₀ : (SSet.yonedaEquiv.symm f.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = x)
    (hf₁ : (SSet.yonedaEquiv.symm f.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = y)
    (hg₀ : (SSet.yonedaEquiv.symm g.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = y)
    (hg₁ : (SSet.yonedaEquiv.symm g.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = w)
    (hh₀ : (SSet.yonedaEquiv.symm h.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = x)
    (hh₁ : (SSet.yonedaEquiv.symm h.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = w) {u m v}
    (hm : HomotopyClass.precomp (endRestrict z 1 hf₁) W m =
      HomotopyClass.precomp (endRestrict z 0 hf₀) W u)
    (hv : HomotopyClass.precomp (endRestrict z 1 hg₁) W v =
      HomotopyClass.precomp (endRestrict z 0 hg₀) W m) :
    HomotopyClass.precomp (endRestrict z 1 hh₁) W v =
      HomotopyClass.precomp (endRestrict z 0 hh₀) W u := by
  let q : Δ[2] ⟶ C := SSet.yonedaEquiv.symm σ.simplex
  have face : ∀ (i : Fin 3) (a : C _⦋1⦌), C.δ i σ.simplex = a →
      stdSimplex.δ i ≫ q = SSet.yonedaEquiv.symm a := fun i a ha => by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ha]
  let ρ := fun (i : Fin 3) (a : C _⦋1⦌) (ha : C.δ i σ.simplex = a) =>
    sliceOver.restrict (SSet.const z : Δ[0] ⟶ C) (stdSimplex.δ i) (face i a ha)
  have hvert : ∀ (i : Fin 3) (j : Fin 2),
      (SSet.const (stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]) ≫ stdSimplex.δ i =
        (SSet.const (stdSimplex.obj₀Equiv.symm (i.succAbove j)) : Δ[0] ⟶ (Δ[2] : SSet.{u})) :=
    fun i j => (const_comp _ _).trans
      (congrArg SSet.const (SSet.stdSimplex.ext _ _ fun _ => rfl))
  -- restriction to a vertex through either edge at it
  have corner : ∀ (i i' : Fin 3) (j j' : Fin 2) (a a' : C _⦋1⦌) (ha : C.δ i σ.simplex = a)
      (ha' : C.δ i' σ.simplex = a') (p : C _⦋0⦌)
      (hp : (SSet.yonedaEquiv.symm a).app _ (stdSimplex.obj₀Equiv.symm j) = p)
      (hp' : (SSet.yonedaEquiv.symm a').app _ (stdSimplex.obj₀Equiv.symm j') = p),
      i.succAbove j = i'.succAbove j' →
      ∀ c, HomotopyClass.precomp (ρ i a ha) W (HomotopyClass.precomp (endRestrict z j hp) W c) =
        HomotopyClass.precomp (ρ i' a' ha') W (HomotopyClass.precomp (endRestrict z j' hp') W c) :=
    fun i i' j j' a a' ha ha' p hp hp' hij c => by
      have e : ρ i a ha ≫ endRestrict z j hp = ρ i' a' ha' ≫ endRestrict z j' hp' := by
        simp only [ρ, endRestrict]
        rw [sliceOver_restrict_restrict, sliceOver_restrict_restrict]
        congr 1
        rw [hvert, hvert, hij]
      have := congrFun (HomotopyClass.precomp_comp (ρ i a ha) (endRestrict z j hp) W) c
      rw [e, HomotopyClass.precomp_comp] at this
      exact this.symm
  have hinj : Function.Injective (HomotopyClass.precomp (ρ 1 h.edge σ.d₁) W) := by
    refine ((?_ : HigherCat.IsWeakEquivalence (ρ 1 h.edge σ.d₁)) W).injective
    refine (isWeakEquivalence_endRestrict_one hh₁).of_comp_right ?_
    simp only [ρ, endRestrict]
    rw [sliceOver_restrict_restrict]
    refine isWeakEquivalence_restrict_of_isOrth z q _ _ ?_
    rw [hvert]
    exact (LiftsHomotopiesFromOne.altSliceOver_forget z).isOrth_const_last 2 q
  refine hinj ?_
  rw [corner 1 0 1 1 _ _ σ.d₁ σ.d₀ w hh₁ hg₁ rfl, hv,
    corner 0 2 0 1 _ _ σ.d₀ σ.d₂ y hg₀ hf₁ rfl, hm,
    corner 2 1 0 0 _ _ σ.d₂ σ.d₁ x hf₀ hh₀ rfl]

/-- **Invertible edges are orthogonal.**  An edge with an inverse is orthogonal at its source to
the fat slice over every object. -/
theorem isOrth_of_invStruct {f : Edge x y} (I : f.InvStruct) (z : C _⦋0⦌) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
      (SSet.yonedaEquiv.symm f.edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  have h₀ : ∀ {a b : C _⦋0⦌} (r : Edge a b),
      (SSet.yonedaEquiv.symm r.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = a := fun r =>
    (yonedaEquiv_symm_app_zero _).trans r.src_eq
  have h₁ : ∀ {a b : C _⦋0⦌} (r : Edge a b),
      (SSet.yonedaEquiv.symm r.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = b := fun r =>
    (yonedaEquiv_symm_app_one _).trans r.tgt_eq
  -- degenerate edges
  have hid : ∀ a : C _⦋0⦌, HigherCat.IsWeakEquivalence (endRestrict z 0 (h₀ (Edge.id a))) := fun a => by
    refine (isOrth_iff_isWeakEquivalence_endRestrict _).1 ?_
    rw [Edge.id_edge, show SSet.yonedaEquiv.symm (C.σ 0 a) = SSet.const a from
      (Equiv.symm_apply_eq _).2 (congrArg (fun r : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => C.map r.op a)
        (Subsingleton.elim _ _))]
    exact (LiftsHomotopiesFromOne.altSliceOver_forget z).isOrth_const_zero_const a
  rw [isOrth_iff_isWeakEquivalence_endRestrict (h₀ f)]
  intro W _
  have transport : ∀ {a b : C _⦋0⦌} (r : Edge a b) u, ∃ v,
      HomotopyClass.precomp (endRestrict z 1 (h₁ r)) W v =
        HomotopyClass.precomp (endRestrict z 0 (h₀ r)) W u := fun r u =>
    (isWeakEquivalence_endRestrict_one (h₁ r) W).surjective _
  refine ⟨fun u u' huu => ?_, fun c => ?_⟩
  · obtain ⟨m, hm⟩ := transport f u
    obtain ⟨v, hv⟩ := transport I.inv m
    have e := precomp_endRestrict_triangle I.homInvId W (h₀ f) (h₁ f) (h₀ _) (h₁ _) (h₀ _)
      (h₁ _) hm hv
    have e' := precomp_endRestrict_triangle I.homInvId W (h₀ f) (h₁ f) (h₀ _) (h₁ _) (h₀ _)
      (h₁ _) (hm.trans huu) hv
    exact (hid x W).injective (e.symm.trans e')
  · obtain ⟨m, hm⟩ := (isWeakEquivalence_endRestrict_one (h₁ f) W).surjective c
    obtain ⟨p, hp⟩ := (hid y W).surjective
      (HomotopyClass.precomp (endRestrict z 1 (h₁ (Edge.id y))) W m)
    obtain ⟨u, hu⟩ := transport I.inv p
    obtain ⟨m', hm'⟩ := transport f u
    have e := precomp_endRestrict_triangle I.invHomId W (h₀ _) (h₁ _) (h₀ f) (h₁ f) (h₀ _)
      (h₁ _) hu hm'
    obtain rfl := (isWeakEquivalence_endRestrict_one (h₁ (Edge.id y)) W).injective (e.trans hp)
    exact ⟨u, hm'.symm.trans hm⟩

/-- An invertible edge is orthogonal at its source to all fat slices. -/
theorem isOrth_of_isInvertibleEdge {e : C _⦋1⦌} (he : C.IsInvertibleEdge e) (z : C _⦋0⦌) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)) (SSet.yonedaEquiv.symm e)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  obtain ⟨I⟩ := he
  exact isOrth_of_invStruct I z

/-- An edge that is orthogonal at its source to all fat slices is invertible. -/
theorem isInvertibleEdge_of_isOrth (f : Edge x y)
    (h : ∀ z : C _⦋0⦌, IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
      (SSet.yonedaEquiv.symm f.edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    C.IsInvertibleEdge f.edge := by
  rw [isInvertibleEdge_iff_isIso_homMk]
  obtain ⟨g, hg : _ ≫ g = _⟩ :=
    (IsOrth.bijective_homMk_comp f (h x)).surjective (𝟙 _)
  refine ⟨g, hg, (IsOrth.bijective_homMk_comp f (h y)).injective ?_⟩
  rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]

end InfinityCat
