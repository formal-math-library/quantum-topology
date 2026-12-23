import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.CoreflectionFibre
import Canon.Lemmas.InfinityCat.LocalObjects.HomotopyLifting
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.PullbackSliceColimit

/-!
# Right adjoints from representability in the homotopy category

Let `F : C ⟶ D` be a functor of quasicategories, `C` having colimits of the boundaries of
simplices and `F` preserving them, and `d` an object of `D`.  Let `ε : F a ⟶ d` be such that in
the homotopy categories every `F x ⟶ d` factors through `ε` by the image of a map `x ⟶ a`, and every
endomorphism of `a` whose image fixes `ε` is invertible (for instance, `ε` induces bijections on
maps).  Then `ε` is strongly final in `F / d`: every object has an edge to it, and the colimit of
a boundary maps to it so that the boundary can be filled backwards along `F / d ⟶ C`, which lifts
homotopies from the end `1`.  If every `d` has such an arrow, `F` has a right adjoint.  So for
such functors adjoints can be found in the homotopy categories (compare Nguyen, Raptis and
Schrade, *Adjoint functor theorems for ∞-categories*, Theorem 3.3.1).

## Main results

* `InfinityCat.isStronglyFinal_of_isIso_endomorphism`: a vertex that every vertex maps to and
  whose endomorphisms lie over invertible edges, along a map lifting homotopies from the end `1`,
  is strongly final, if boundaries have colimits.
* `InfinityCat.overObjects.isStronglyFinal_pointOfEdge`: the criterion.
* `InfinityCat.exists_adjunction_of_homMk`: the adjunction.
* `InfinityCat.exists_adjunction_of_isLeftAdjoint`: a functor that is left adjoint on homotopy
  categories, of a source with such colimits, preserving them, has a right adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (cls component)
open SSet.Truncated (HomotopyCategory)

/-- If boundaries have colimits in `E` and `p : E ⟶ C` lifts homotopies from the end `1`, a
vertex to which every vertex has an edge, and all whose endomorphisms lie over invertible edges,
is strongly final. -/
theorem isStronglyFinal_of_isIso_endomorphism {E C : SSet.{u}} [Quasicategory E] [Quasicategory C]
    (hE : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{u}) E) {p : E ⟶ C}
    (hp : LiftsHomotopiesFromOne p) {u : E _⦋0⦌} (hw : ∀ x : E _⦋0⦌, Nonempty (Edge x u))
    (hiso : ∀ e : Edge u u, IsIso (HomotopyCategory.homMk (e.map p).toTruncated)) :
    IsStronglyFinal u := by
  intro n σ hσ
  obtain ⟨h, v, h₀, hh⟩ := hE n σ
  obtain ⟨h₁, -⟩ := id hh
  obtain ⟨b⟩ := hw v
  obtain ⟨G, G₀, G₁, -⟩ := MapEdge.exists_cls_eq (cls h h₀ h₁ ≫ constCls _ b)
  let last := boundaryVertex.{u} n (Fin.last (n + 1))
  let e : Edge u u := (component G G₀ G₁ last).ofEq hσ (InitialVertex.const_app_zero u last)
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk (e.map p) (hiso e)
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hA : ∀ x : (Δ[n + 1] : SSet.{u}) _⦋0⦌, x ∈ A.obj (op ⦋0⦌) := fun x => by
    change x ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨φ, hφ, hφ₁⟩ := exists_cylinder_extension A hA (G ≫ p) (SSet.const (p.app _ u))
    (by rw [← Category.assoc, G₁, const_comp, comp_const]) fun m c _ hc => by
      refine ⟨I.ofEq (congrArg (fun k => p.app _
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)))
        (Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => ?_)))⟩
      have hs : Function.Surjective (stdSimplex.asOrderHom c) := by
        by_contra h
        exact hc h
      obtain ⟨i, hi⟩ := hs (Fin.last (n + 1))
      exact le_antisymm
        (hi.symm.le.trans ((stdSimplex.asOrderHom c).monotone (Fin.le_last i))) (Fin.le_last _)
  obtain ⟨L, hL, -, -⟩ := hp A φ G (SSet.const u) hφ.symm
    (by rw [hφ₁, const_comp]) (G₁.trans (comp_const _ _).symm)
  refine ⟨ι₀ ≫ L, ?_⟩
  rw [← G₀, ← hL, ← Category.assoc, ← Category.assoc]
  rfl

namespace overObjects

variable {C D : SSet.{u}}

/-- The collapse of the square onto the triangle, the edge over the end `1` going to the
vertex `2`. -/
noncomputable def collapse : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  mapOfPair ⟨fun x => if x.2 = 0 then (if x.1 = 0 then 0 else 1) else 2, by
    have : ∀ a b a' b' : Fin 2, a ≤ a' → b ≤ b' →
        (if b = 0 then (if a = 0 then (0 : Fin 3) else 1) else 2) ≤
          (if b' = 0 then (if a' = 0 then (0 : Fin 3) else 1) else 2) := by decide
    exact fun x y h => this _ _ _ _ h.1 h.2⟩

/-- In a homotopy over an edge with constant end, the image of the edge followed by the arrow at
its target is the arrow at its source. -/
theorem homMk_comp_homMk_of_edge [Quasicategory D] {F : C ⟶ D} {d : D _⦋0⦌} {a b : C _⦋0⦌}
    (H : Δ[1] ⊗ Δ[1] ⟶ D) (f : Edge a b) (δ : Edge (F.app _ a) d) (ε : Edge (F.app _ b) d)
    (H₀ : ι₀ ≫ H = SSet.yonedaEquiv.symm f.edge ≫ F) (H₁ : ι₁ ≫ H = SSet.const d)
    (hδ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H =
      SSet.yonedaEquiv.symm δ.edge)
    (hε : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ H =
      SSet.yonedaEquiv.symm ε.edge) :
    HomotopyCategory.homMk (f.map F).toTruncated ≫ HomotopyCategory.homMk ε.toTruncated =
      HomotopyCategory.homMk δ.toTruncated := by
  have hedge : ∀ (r : Δ[1] ⟶ Δ[1] ⊗ Δ[1]) (z : D _⦋1⦌), r ≫ H = SSet.yonedaEquiv.symm z →
      H.app _ (SSet.yonedaEquiv r) = z := fun r z h => by
    rw [← SSet.yonedaEquiv_comp, h, Equiv.apply_symm_apply]
  have e₀ : H.app _ (squareEdge 0 0 1 0 (Fin.zero_le _) le_rfl).edge = (f.map F).edge := by
    refine Eq.trans ?_ ((hedge ι₀ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm f.edge ≫ F))
      (H₀.trans (Equiv.symm_apply_apply _ _).symm)).trans ?_)
    · exact congrArg (H.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
  have e₁ : H.app _ (squareEdge 0 1 1 1 (Fin.zero_le _) le_rfl).edge = D.σ 0 d := by
    refine Eq.trans ?_ ((hedge ι₁ (SSet.yonedaEquiv (SSet.const d : Δ[1] ⟶ D))
      (H₁.trans (Equiv.symm_apply_apply _ _).symm)).trans
        (const_app_edge d (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))))
    exact congrArg (H.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  have e₂ : H.app _ (squareEdge 0 0 0 1 le_rfl (Fin.zero_le _)).edge = δ.edge := by
    refine Eq.trans ?_ (hedge _ _ hδ)
    exact congrArg (H.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  have e₃ : H.app _ (squareEdge 1 0 1 1 le_rfl (Fin.zero_le _)).edge = ε.edge := by
    refine Eq.trans ?_ (hedge _ _ hε)
    exact congrArg (H.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  have h₀₀ : H.app _ (squareVertex 0 0) = F.app _ a := by
    rw [← (f.map F).src_eq, ← e₀, ← SSet.δ_naturality_apply, SSet.Edge.src_eq]
  have h₁₁ : H.app _ (squareVertex 1 1) = d := by
    rw [← ε.tgt_eq, ← e₃, ← SSet.δ_naturality_apply, SSet.Edge.tgt_eq]
  let dg : Edge (F.app _ a) d :=
    ((squareEdge 0 0 1 1 (Fin.zero_le _) (Fin.zero_le _)).map H).ofEq h₀₀ h₁₁
  have s : Edge.CompStruct (f.map F) ε dg := ((squareComp 1 0).map H).ofEq e₀ e₃ rfl
  have t : Edge.CompStruct δ (Edge.id d) dg := ((squareComp 0 1).map H).ofEq e₂ e₁ rfl
  rw [HomotopyCategory.homMk_comp_homMk s.toTruncated,
    ← HomotopyCategory.homMk_comp_homMk t.toTruncated]
  exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)

/-- The values at the ends of the map of an edge are the ends of the edge. -/
theorem yonedaEquiv_symm_app_rev (w : D _⦋1⦌) (i : Fin 2) :
    (SSet.yonedaEquiv.symm w).app _ (stdSimplex.obj₀Equiv.symm i.rev) = D.δ i w := by
  rw [← δ_yonedaEquiv_eq_app, Equiv.apply_symm_apply]

variable {F : C ⟶ D} {d : D _⦋0⦌}

/-- An arrow from a value of `F` to `d`, as an object over `d`, given as a map from the point. -/
noncomputable def pointOfEdge {a : C _⦋0⦌} (ε : Edge (F.app _ a) d) : Δ[0] ⟶ overObjects F d :=
  mk (SSet.yonedaEquiv.symm a) (snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge)
    (by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm a), Equiv.apply_symm_apply]
      refine Eq.trans ?_ ε.src_eq
      rw [← yonedaEquiv_symm_app_rev ε.edge 1]
      exact congrArg ((SSet.yonedaEquiv.symm ε.edge).app _)
        (SSet.stdSimplex.ext _ _ fun _ => rfl))
    (by
      rw [← SSet.yonedaEquiv_symm_zero]
      refine SSet.yonedaEquiv.injective ?_
      rw [Equiv.apply_symm_apply]
      refine Eq.trans ?_ ε.tgt_eq
      rw [← yonedaEquiv_symm_app_rev ε.edge 0]
      exact congrArg ((SSet.yonedaEquiv.symm ε.edge).app _)
        (SSet.stdSimplex.ext _ _ fun _ => rfl))

/-- The arrow of an object over `d` given as a map from the point. -/
theorem homotopy_pointOfEdge {a : C _⦋0⦌} (ε : Edge (F.app _ a) d) :
    homotopy (pointOfEdge ε) = snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge :=
  homotopy_mk _ _ _ _

/-- The object of `C` of an object over `d` given as a map from the point. -/
theorem pointOfEdge_base {a : C _⦋0⦌} (ε : Edge (F.app _ a) d) :
    pointOfEdge ε ≫ base F d = SSet.yonedaEquiv.symm a :=
  mk_base _ _ _ _

/-- An object over `d` has an edge to an arrow through which every arrow factors in the homotopy
category. -/
theorem nonempty_edge_pointOfEdge [Quasicategory D] {a : C _⦋0⦌} (ε : Edge (F.app _ a) d)
    (hsurj : ∀ (x : C _⦋0⦌) (δ : Edge (F.app _ x) d), ∃ f : Edge x a,
      HomotopyCategory.homMk (f.map F).toTruncated ≫ HomotopyCategory.homMk ε.toTruncated =
        HomotopyCategory.homMk δ.toTruncated)
    (x : (overObjects F d) _⦋0⦌) : Nonempty (Edge x (SSet.yonedaEquiv (pointOfEdge ε))) := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let fx : Δ[0] ⟶ overObjects F d := SSet.yonedaEquiv.symm x
  let x₀ : C _⦋0⦌ := SSet.yonedaEquiv (fx ≫ base F d)
  let r : Δ[1] ⟶ D := lift (SSet.const pt) (𝟙 Δ[1]) ≫ homotopy fx
  have hr : homotopy fx = snd _ _ ≫ r := by
    ext ⟨⟨q⟩⟩ ⟨z, t⟩
    exact congrArg (fun z => (homotopy fx).app _ (z, t))
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
  have hend : ∀ j : Fin 2, r.app _ (stdSimplex.obj₀Equiv.symm j) =
      (homotopy fx).app _ (pt, stdSimplex.obj₀Equiv.symm j) := fun j =>
    congrArg (fun z => (homotopy fx).app _ (z, stdSimplex.obj₀Equiv.symm j))
      (InitialVertex.const_app_zero pt (stdSimplex.obj₀Equiv.symm j))
  have hι₀ : (ι₀ : (Δ[0] : SSet.{u}) ⟶ _).app _ pt = (pt, stdSimplex.obj₀Equiv.symm 0) :=
    Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)
  have hι₁ : (ι₁ : (Δ[0] : SSet.{u}) ⟶ _).app _ pt = (pt, stdSimplex.obj₀Equiv.symm 1) :=
    Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)
  let δ : Edge (F.app _ x₀) d := Edge.mk (SSet.yonedaEquiv r)
    ((δ_yonedaEquiv_eq_app r 1).trans ((hend 0).trans
      ((congrArg ((homotopy fx).app _) hι₀).symm.trans
        ((congrArg (fun φ : Δ[0] ⟶ D => φ.app _ pt) (ι₀_homotopy fx)).trans
          (congrArg (fun z => F.app _ ((fx ≫ base F d).app _ z))
            (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))))))
    ((δ_yonedaEquiv_eq_app r 0).trans ((hend 1).trans
      ((congrArg ((homotopy fx).app _) hι₁).symm.trans
        ((congrArg (fun φ : Δ[0] ⟶ D => φ.app _ pt) (ι₁_homotopy fx)).trans
          (InitialVertex.const_app_zero d pt)))))
  obtain ⟨f, hf⟩ := hsurj x₀ δ
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (f.map F) ε δ).2 hf
  let τ : Δ[2] ⟶ D := SSet.yonedaEquiv.symm s.simplex
  have c₀ : ι₀ ≫ collapse = SSet.stdSimplex.δ 2 := by
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => ?_)
    fin_cases l <;> rfl
  have c₁ : ι₁ ≫ collapse = SSet.const (stdSimplex.obj₀Equiv.symm 2) := by
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => ?_)
    fin_cases l <;> rfl
  have cδ : ∀ i : Fin 2, (SSet.stdSimplex.δ (n := 0) i ▷ Δ[1]) ≫ collapse =
      snd _ _ ≫ SSet.stdSimplex.δ i.castSucc := fun i => by
    refine SSet.hom_ext fun ⟨⟨q⟩⟩ => ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ =>
      SSet.stdSimplex.ext _ _ fun l => ?_
    exact (by decide : ∀ (i : Fin 2) (z : Fin 1) (b : Fin 2),
      (if b = 0 then (if i.succAbove z = 0 then (0 : Fin 3) else 1) else 2) =
        i.castSucc.succAbove b) i (z l) (t l)
  let g : Δ[1] ⟶ overObjects F d := mk (SSet.yonedaEquiv.symm f.edge) (collapse ≫ τ)
    (by
      rw [← Category.assoc, c₀, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂]
      exact (SSet.yonedaEquiv_symm_comp _ _).symm)
    (by
      rw [← Category.assoc, c₁, const_comp]
      refine congrArg SSet.const ?_
      rw [← ε.tgt_eq, ← yonedaEquiv_symm_app_rev ε.edge 0, ← s.d₀,
        ← stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg (τ.app _) (SSet.stdSimplex.ext _ _ fun _ => rfl))
  have hg : ∀ i : Fin 2, (overObjects F d).δ i (SSet.yonedaEquiv g) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (n := 0) i ≫ g) := fun i => by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨Edge.mk (SSet.yonedaEquiv g) ?_ ?_⟩
  · rw [hg, ← SSet.yonedaEquiv.eq_symm_apply]
    refine hom_ext ?_ ?_
    · rw [Category.assoc, mk_base, stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq]
      exact Equiv.symm_apply_apply _ _
    · rw [homotopy_comp, homotopy_mk, reassoc_of% (cδ 1)]
      change snd _ _ ≫ SSet.stdSimplex.δ 1 ≫ τ = homotopy fx
      rw [hr, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁]
      exact congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _)
  · rw [hg]
    refine congrArg SSet.yonedaEquiv (hom_ext ?_ ?_)
    · rw [Category.assoc, mk_base, pointOfEdge_base, stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq]
    · rw [homotopy_comp, homotopy_mk, homotopy_pointOfEdge, reassoc_of% (cδ 0)]
      change snd _ _ ≫ SSet.stdSimplex.δ 0 ≫ τ = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀]

/-- An endomorphism of an arrow over `d` lies over an invertible edge if the endomorphisms of the
source of the arrow that fix it in the homotopy category are invertible. -/
theorem isIso_map_base [Quasicategory C] [Quasicategory D] {a : C _⦋0⦌} (ε : Edge (F.app _ a) d)
    (hend : ∀ f : Edge a a,
      HomotopyCategory.homMk (f.map F).toTruncated ≫ HomotopyCategory.homMk ε.toTruncated =
        HomotopyCategory.homMk ε.toTruncated → IsIso (HomotopyCategory.homMk f.toTruncated))
    (e : Edge (SSet.yonedaEquiv (pointOfEdge ε)) (SSet.yonedaEquiv (pointOfEdge ε))) :
    IsIso (HomotopyCategory.homMk (e.map (base F d)).toTruncated) := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let fe : Δ[1] ⟶ overObjects F d := SSet.yonedaEquiv.symm e.edge
  have hends : ∀ i : Fin 2, SSet.stdSimplex.δ (n := 0) i ≫ fe = pointOfEdge ε := fun i => by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    fin_cases i
    · exact (congrArg SSet.yonedaEquiv.symm e.tgt_eq).trans (Equiv.symm_apply_apply _ _)
    · exact (congrArg SSet.yonedaEquiv.symm e.src_eq).trans (Equiv.symm_apply_apply _ _)
  have hb : (base F d).app _ (SSet.yonedaEquiv (pointOfEdge ε)) = a := by
    rw [← SSet.yonedaEquiv_comp, pointOfEdge_base, Equiv.apply_symm_apply]
  have hiso : ∀ {x y x' y' : C _⦋0⦌} (c : Edge x y) (h : x = x') (h' : y = y'),
      IsIso (HomotopyCategory.homMk (c.ofEq h h').toTruncated) →
        IsIso (HomotopyCategory.homMk c.toTruncated) := by
    rintro x y _ _ c rfl rfl hc
    exact hc
  refine hiso _ hb hb (hend _ (homMk_comp_homMk_of_edge (homotopy fe) _ ε ε ?_ ?_ ?_ ?_))
  · exact (ι₀_homotopy fe).trans (congrArg (· ≫ F) (SSet.yonedaEquiv_symm_comp _ _))
  · exact ι₁_homotopy fe
  all_goals
    refine Eq.trans ?_ (show lift (SSet.const pt) (𝟙 Δ[1]) ≫ homotopy (pointOfEdge ε) = _ from by
      rw [homotopy_pointOfEdge, ← Category.assoc, lift_snd, Category.id_comp])
  · rw [← hends 1, homotopy_comp, ← Category.assoc]
    rfl
  · rw [← hends 0, homotopy_comp, ← Category.assoc]
    rfl

/-- An arrow out of a value of `F` to `d` through which every such arrow factors in the homotopy
category, and whose source has no other endomorphisms over it than invertible ones, is strongly
final in `F / d`, if `C` has and `F` preserves colimits of boundaries. -/
theorem isStronglyFinal_pointOfEdge [Quasicategory C] [Quasicategory D] (F : C ⟶ D)
    (hC : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{u}) C)
    (hF : ∀ n : ℕ, PreservesColimitsOfShape (∂Δ[n + 1] : SSet.{u}) F)
    {d : D _⦋0⦌} {a : C _⦋0⦌} (ε : Edge (F.app _ a) d)
    (hsurj : ∀ (x : C _⦋0⦌) (δ : Edge (F.app _ x) d), ∃ f : Edge x a,
      HomotopyCategory.homMk (f.map F).toTruncated ≫ HomotopyCategory.homMk ε.toTruncated =
        HomotopyCategory.homMk δ.toTruncated)
    (hend : ∀ f : Edge a a,
      HomotopyCategory.homMk (f.map F).toTruncated ≫ HomotopyCategory.homMk ε.toTruncated =
        HomotopyCategory.homMk ε.toTruncated → IsIso (HomotopyCategory.homMk f.toTruncated)) :
    IsStronglyFinal (SSet.yonedaEquiv (pointOfEdge ε)) :=
  let sq := IsPullback.of_hasPullback F (altSliceOver.forget (SSet.yonedaEquiv.symm d))
  isStronglyFinal_of_isIso_endomorphism
    (fun n => hasColimitsOfShape_of_isPullback sq (hC n) (hF n))
    ((LiftsHomotopiesFromOne.altSliceOver_forget d).of_isPullback sq.flip)
    (nonempty_edge_pointOfEdge ε hsurj) (isIso_map_base ε hend)

/-- An object over `d` is the point of an arrow if it has the same source and the same arrow. -/
theorem eq_yonedaEquiv_pointOfEdge {a : C _⦋0⦌} (ε : Edge (F.app _ a) d)
    {u : (overObjects F d) _⦋0⦌} (hb : (base F d).app _ u = a)
    (hh : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      homotopy (SSet.yonedaEquiv.symm u) = SSet.yonedaEquiv.symm ε.edge) :
    u = SSet.yonedaEquiv (pointOfEdge ε) := by
  rw [← SSet.yonedaEquiv.symm_apply_eq]
  refine hom_ext ((SSet.yonedaEquiv_symm_comp _ _).trans ?_) ?_
  · rw [hb, pointOfEdge_base]
  · rw [homotopy_pointOfEdge, ← hh, ← Category.assoc]
    refine SSet.hom_ext fun ⟨⟨q⟩⟩ => ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ => ?_
    exact congrArg (fun z => (homotopy (SSet.yonedaEquiv.symm u)).app _ (z, t))
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)

end overObjects

/-- A functor for which every object has, in the homotopy category, an arrow from a value through
which the other such arrows factor, its source having only invertible endomorphisms over it, has
a right adjoint if the source has and the functor preserves colimits of boundaries. -/
theorem exists_adjunction_of_homMk {C D : SSet.QCat.{u}} [Quasicategory C.obj]
    [Quasicategory D.obj] (F : C ⟶ D)
    (hC : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{u}) C.obj)
    (hF : ∀ n : ℕ, PreservesColimitsOfShape (∂Δ[n + 1] : SSet.{u}) F.hom)
    (h : ∀ d : D.obj _⦋0⦌, ∃ (a : C.obj _⦋0⦌) (ε : Edge (F.hom.app _ a) d),
      (∀ (x : C.obj _⦋0⦌) (δ : Edge (F.hom.app _ x) d), ∃ f : Edge x a,
        HomotopyCategory.homMk (f.map F.hom).toTruncated ≫ HomotopyCategory.homMk ε.toTruncated =
          HomotopyCategory.homMk δ.toTruncated) ∧
      ∀ f : Edge a a,
        HomotopyCategory.homMk (f.map F.hom).toTruncated ≫ HomotopyCategory.homMk ε.toTruncated =
          HomotopyCategory.homMk ε.toTruncated → IsIso (HomotopyCategory.homMk f.toTruncated)) :
    ∃ G : D ⟶ C, Nonempty (Adjunction F G) :=
  exists_adjunction_of_overObjects F fun d =>
    let ⟨_, ε, hsurj, hend⟩ := h d
    ⟨_, overObjects.isStronglyFinal_pointOfEdge F.hom hC hF ε hsurj hend⟩

/-- A functor that has a right adjoint on homotopy categories has one, if its source has and it
preserves colimits of boundaries. -/
theorem exists_adjunction_of_isLeftAdjoint {C D : SSet.QCat.{u}} [Quasicategory C.obj]
    [Quasicategory D.obj] (F : C ⟶ D)
    (hC : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{u}) C.obj)
    (hF : ∀ n : ℕ, PreservesColimitsOfShape (∂Δ[n + 1] : SSet.{u}) F.hom)
    [(Truncated.mapHomotopyCategory ((truncation 2).map F.hom)).IsLeftAdjoint] :
    ∃ G : D ⟶ C, Nonempty (Adjunction F G) := by
  let L := Truncated.mapHomotopyCategory ((truncation 2).map F.hom)
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint L
  refine exists_adjunction_of_homMk F hC hF fun d => ?_
  obtain ⟨a, ha⟩ : ∃ a : C.obj _⦋0⦌,
      L.rightAdjoint.obj (HomotopyCategory.mk d) = HomotopyCategory.mk a :=
    ⟨_, rfl⟩
  let η : HomotopyCategory.mk (V := (truncation 2).obj D.obj) (F.hom.app _ a) ⟶
      HomotopyCategory.mk d := L.map (eqToHom ha.symm) ≫ adj.counit.app _
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq η
  have hL : ∀ {x : C.obj _⦋0⦌} (f : Edge x a),
      HomotopyCategory.homMk (f.map F.hom).toTruncated ≫ HomotopyCategory.homMk ε.toTruncated =
        (adj.homEquiv _ _).symm (HomotopyCategory.homMk f.toTruncated ≫ eqToHom ha.symm) :=
    fun f => by
      rw [adj.homEquiv_counit, L.map_comp, hε, Category.assoc]
      rfl
  refine ⟨a, ε, fun x δ => ?_, fun f hf => ?_⟩
  · obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq
      (adj.homEquiv (HomotopyCategory.mk x) _ (HomotopyCategory.homMk δ.toTruncated) ≫ eqToHom ha)
    refine ⟨f, (hL f).trans ?_⟩
    rw [hf, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact (adj.homEquiv _ _).symm_apply_apply _
  · have h : (adj.homEquiv _ _).symm (HomotopyCategory.homMk f.toTruncated ≫ eqToHom ha.symm) =
        (adj.homEquiv _ _).symm (eqToHom ha.symm) := by
      rw [← hL, hf, hε, adj.homEquiv_counit]
      rfl
    rw [show HomotopyCategory.homMk f.toTruncated = 𝟙 _ from
      (cancel_mono (eqToHom ha.symm)).1 (((adj.homEquiv _ _).symm.injective h).trans
        (Category.id_comp _).symm)]
    infer_instance

end InfinityCat
