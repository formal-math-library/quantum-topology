import Canon.Lemmas.InfinityCat.CommaInitial
import Canon.Lemmas.InfinityCat.IndPreservation.ModelSpheres
import Canon.Lemmas.InfinityCat.IndPreservation.StronglyFinalCriterion
import Canon.Lemmas.InfinityCat.IndPreservation.VertexModel
import Canon.Lemmas.InfinityCat.PullbackSliceColimit
import Canon.Lemmas.InfinityCat.SmallModelComma

/-!
# Right exactness on compact generators gives preservation of all colimits

Let `C` be generated under small filtered colimits by a small set `S` of compact objects in which
finite diagrams have colimits, and let `F : C ⟶ E` preserve small filtered colimits and these
finite colimits.  Then every comma category `F / e` has a strongly final vertex, the colimit of a
small model of its objects over `S`; so `F` preserves all colimits.

This is the extension property of Ind-completions (Lurie, *Higher topos theory*,
Proposition 5.5.1.9) for targets that need not be cocomplete.

## Main results

* `InfinityCat.exists_isStronglyFinal_overObjects_of_generates`: the final objects, as filtered
  colimits of generators.
* `InfinityCat.exists_isStronglyFinal_overObjects_of_rightExact`: the final objects when every
  object is such a colimit.
* `InfinityCat.IsColimitCocone.map_of_rightExact`: preservation of colimit cocones.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C E : SSet.{u}} [Quasicategory C] [Quasicategory E] {F : C ⟶ E}

/-- The objects of `F / e` over a small set of objects of `C` are, up to invertible edges, a
small set. -/
theorem exists_small_representatives (hE : HasSmallFillers.{w} E) (S : Set (C _⦋0⦌))
    [Small.{w} S] (e : E _⦋0⦌) :
    ∃ S' : Set ((overObjects F e) _⦋0⦌), Small.{w} S' ∧
      S' ⊆ {v | (overObjects.base F e).app _ v ∈ S} ∧
        ∀ v, (overObjects.base F e).app _ v ∈ S →
          ∃ (v' : (overObjects F e) _⦋0⦌) (ε : Edge v v'), v' ∈ S' ∧ Nonempty ε.InvStruct := by
  have hq := overObjects.liftsHomotopiesFromOne_base F e
  have := overObjects.quasicategory F e
  let q := overObjects.base F e
  let S₀ : Type u := {s : S // ∃ v, q.app _ v = s.1}
  choose v₀ hv₀ using fun s : S₀ => s.2
  let arrow : (overObjects F e) _⦋0⦌ → ((Δ[1] : SSet.{u}) ⟶ E) := fun v =>
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
      overObjects.homotopy (SSet.yonedaEquiv.symm v)
  have arrow₀ : ∀ v d, (arrow v).app d (endSimplex d 0) =
      (SSet.const (F.app _ (q.app _ v)) : (Δ[0] : SSet.{u}) ⟶ E).app d
        ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app d (endSimplex d 0)) := fun v d => by
    refine (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ E => φ.app d
      ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app d (endSimplex d 0)))
      (overObjects.ι₀_homotopy (SSet.yonedaEquiv.symm v))).trans ?_
    rw [yonedaEquiv_symm_zero, const_comp, const_comp]
  have arrow₁ : ∀ v d, (arrow v).app d (endSimplex d 1) =
      (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E).app d
        ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app d (endSimplex d 1)) := fun v d =>
    congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ E => φ.app d
      ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app d (endSimplex d 1)))
      (overObjects.ι₁_homotopy (SSet.yonedaEquiv.symm v))
  have hσ : ∀ v v', q.app _ v = q.app _ v' →
      ∂Δ[1].ι ≫ arrow v = ∂Δ[1].ι ≫ arrow v' := fun v v' h => by
    ext d ⟨t, ht⟩
    obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
    change (arrow v).app d (endSimplex d i) = (arrow v').app d (endSimplex d i)
    fin_cases i
    · exact (arrow₀ v d).trans ((congrArg (fun z => (SSet.const (F.app _ z) :
        (Δ[0] : SSet.{u}) ⟶ E).app d _) h).trans (arrow₀ v' d).symm)
    · exact (arrow₁ v d).trans (arrow₁ v' d).symm
  choose T hT hTσ hTcov using fun s : S₀ => hE 0 (∂Δ[1].ι ≫ arrow (v₀ s))
  have hTend : ∀ (s : S₀) (r : T s) d i, r.1.app d (endSimplex d i) =
      (arrow (v₀ s)).app d (endSimplex d i) := fun s r d i =>
    congrArg (fun φ : (∂Δ[1] : SSet.{u}) ⟶ E => φ.app d
      ⟨endSimplex d i, (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by
        simp [boundary_obj_eq_univ])⟩) (hTσ s r.1 r.2)
  have hend : ∀ (d : SimplexCategoryᵒᵖ) (o : (Δ[0] : SSet.{u}).obj d) (i : Fin 2),
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app d (endSimplex d i) = o :=
    fun d o i => SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  let rep : (Σ s : S₀, T s) → ((overObjects F e) _⦋0⦌) := fun p =>
    SSet.yonedaEquiv (overObjects.mk (SSet.const p.1.1.1) (snd (Δ[0] : SSet.{u}) Δ[1] ≫ p.2.1)
      (by
        ext d o
        refine (hTend p.1 p.2 d 0).trans ((arrow₀ _ d).trans ?_)
        rw [hend d o 0, hv₀, const_comp]
        rfl)
      (by
        ext d o
        refine (hTend p.1 p.2 d 1).trans ((arrow₁ _ d).trans ?_)
        rw [hend d o 1]
        rfl))
  have hrep : ∀ p, q.app _ (rep p) = p.1.1.1 := fun p => by
    rw [← SSet.yonedaEquiv_comp, overObjects.mk_base, SSet.yonedaEquiv_const]
  refine ⟨Set.range rep, ?_, ?_, fun v hv => ?_⟩
  · have : Small.{w} S₀ := inferInstance
    have : ∀ s, Small.{w} (T s) := hT
    exact small_range _
  · rintro _ ⟨p, rfl⟩
    change q.app _ (rep p) ∈ S
    rw [hrep]
    exact p.1.1.2
  let s : S₀ := ⟨⟨q.app _ v, hv⟩, v, rfl⟩
  obtain ⟨r, hr, H, hH₀, hH₁, hHA⟩ := hTcov s (arrow v) (hσ v (v₀ s) (hv₀ s).symm)
  have hHend : ∀ d (i : Fin 2) (r' : (Δ[1] : SSet.{u}).obj d),
      H.app d (endSimplex d i, r') = (arrow v).app d (endSimplex d i) := fun d i r' =>
    congrArg (fun φ : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ E =>
      φ.app d (⟨endSimplex d i, (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by
        simp [boundary_obj_eq_univ])⟩, r')) hHA
  let ε : Δ[1] ⟶ overObjects F e := overObjects.mk (SSet.const (q.app _ v))
    (CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ H)
    (by
      ext d t
      refine (hHend d 0 t).trans ((arrow₀ v d).trans ?_)
      rw [hend d ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app d t) 0, const_comp]
      rfl)
    (by
      ext d t
      refine (hHend d 1 t).trans ((arrow₁ v d).trans ?_)
      rw [hend d ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app d t) 1]
      rfl)
  have hε₀ : stdSimplex.δ (1 : Fin 2) ≫ ε = SSet.yonedaEquiv.symm v := by
    refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, overObjects.mk_base, comp_const, yonedaEquiv_symm_zero, const_comp]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk]
      ext d ⟨o, t⟩
      refine Eq.trans ?_ (congrArg (fun φ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ E => φ.app d (o, t))
        (show snd (Δ[0] : SSet.{u}) Δ[1] ≫ arrow v =
          overObjects.homotopy (SSet.yonedaEquiv.symm v) by
          rw [← Category.assoc, comp_lift, Category.comp_id]
          refine (congrArg (· ≫ overObjects.homotopy (SSet.yonedaEquiv.symm v)) ?_).trans
            (Category.id_comp _)
          exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
            (by simp)))
      refine Eq.trans (congrArg (fun z => H.app d (t, z)) ?_)
        (congrArg (fun φ : Δ[1] ⟶ E => φ.app d t) hH₀)
      refine SSet.stdSimplex.ext _ _ fun i => ?_
      change (1 : Fin 2).succAbove (stdSimplex.asOrderHom o i) = 0
      rw [Subsingleton.elim (α := Fin 1) (stdSimplex.asOrderHom o i) 0]
      rfl
  have hε₁ : stdSimplex.δ (0 : Fin 2) ≫ ε = SSet.yonedaEquiv.symm (rep ⟨s, r, hr⟩) := by
    rw [Equiv.symm_apply_apply]
    refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, overObjects.mk_base, overObjects.mk_base, comp_const]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, overObjects.homotopy_mk]
      ext d ⟨o, t⟩
      refine Eq.trans (congrArg (fun z => H.app d (t, z)) ?_)
        (congrArg (fun φ : Δ[1] ⟶ E => φ.app d t) hH₁)
      refine SSet.stdSimplex.ext _ _ fun i => ?_
      change (0 : Fin 2).succAbove (stdSimplex.asOrderHom o i) = 1
      rw [Subsingleton.elim (α := Fin 1) (stdSimplex.asOrderHom o i) 0]
      rfl
  let εe : Edge v (rep ⟨s, r, hr⟩) := Edge.mk (SSet.yonedaEquiv ε)
    ((stdSimplex.yonedaEquiv_δ_comp ε 1).symm.trans
      ((congrArg SSet.yonedaEquiv hε₀).trans (Equiv.apply_symm_apply _ _)))
    ((stdSimplex.yonedaEquiv_δ_comp ε 0).symm.trans
      ((congrArg SSet.yonedaEquiv hε₁).trans (Equiv.apply_symm_apply _ _)))
  refine ⟨_, εe, ⟨⟨s, r, hr⟩, rfl⟩, hq.isRightFibration.invStruct_of_degenerate εe
    (t := q.app _ v) ?_⟩
  change q.app _ (SSet.yonedaEquiv ε) = _
  rw [← SSet.yonedaEquiv_comp, overObjects.mk_base]
  exact congrArg (fun g => C.map g (q.app _ v))
    (congrArg Quiver.Hom.op (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))

/-- **Final objects of comma categories over generators.**  If `C` is generated under small
filtered colimits by a small set `S` of compact objects, in the sense that a set of objects that
contains `S` and is closed under these colimits is everything, finite diagrams in `S` have
colimits there, and `F` preserves small filtered colimits and these finite ones, then `F / e` has
a strongly final vertex, whose object of `C` is the colimit of a small filtered diagram in `S`. -/
theorem exists_isStronglyFinal_overObjects_of_generates (hC : HasSmallFillers.{w} C)
    (hE : HasSmallFillers.{w} E) (S : Set (C _⦋0⦌)) [Small.{w} S]
    (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} Cardinal.aleph0 s)
    (hgen : ∀ Q : Set (C _⦋0⦌), S ⊆ Q →
      (∀ (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)] (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌),
        SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K → IsColimitCocone h x →
          (∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ Q) → x ∈ Q) → ∀ x, x ∈ Q)
    (hcolim : ∀ (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)],
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K → HasColimitsOfShape K C)
    (hF : ∀ (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)],
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K → PreservesColimitsOfShape K F)
    (hfin : ∀ (N : SSet.{u}) [N.Finite] (p : N ⟶ C), (∀ k : N _⦋0⦌, p.app _ k ∈ S) →
      ∃ (h : N ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ x ∈ S ∧
        IsColimitCocone (h ≫ F) (F.app _ x))
    (e : E _⦋0⦌) :
    ∃ u : (overObjects F e) _⦋0⦌, IsStronglyFinal u ∧
      ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ C),
        SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K ∧
          IsColimitCocone h ((overObjects.base F e).app _ u) ∧
            ∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ S := by
  have hq := overObjects.liftsHomotopiesFromOne_base F e
  have := overObjects.quasicategory F e
  let q := overObjects.base F e
  have sq : IsPullback q (pullback.snd F (altSliceOver.forget (SSet.yonedaEquiv.symm e))) F
      (altSliceOver.forget (SSet.yonedaEquiv.symm e)) := IsPullback.of_hasPullback _ _
  let P : Set ((overObjects F e) _⦋0⦌) := {v | q.app _ v ∈ S}
  obtain ⟨S', _, hS'P, hrep⟩ := exists_small_representatives (F := F) hE S e
  obtain ⟨J, hJP, hJ, hJfilt, hext⟩ := exists_filtered_model (hC.overObjects hE F e) P S' hS'P
    hrep fun N _ p hp => by
      obtain ⟨h₀, x₀, hp₀, hh₀, hx₀, hh₀F⟩ := hfin N (p ≫ q) hp
      obtain ⟨h, x, h0, hh, -, hx⟩ := exists_isColimitCocone_of_isPullback sq p hp₀ hh₀ hh₀F
      exact ⟨h, x, h0, hh.1, (congrArg (· ∈ S) hx).mpr hx₀⟩
  have : ∀ d, Small.{w} ((J : SSet.{u}).obj d) := hJ
  obtain ⟨h₀, x₀, hp₀, hh₀⟩ := hcolim (J : SSet.{u}) hJfilt (J.ι ≫ q)
  obtain ⟨σ, u, hσ₀, hσ, hσq, hu⟩ := exists_isColimitCocone_of_isPullback sq J.ι hp₀ hh₀
    (hF _ hJfilt h₀ x₀ hh₀)
  obtain ⟨c, hc₀, hc₁, hcJ⟩ := hext u σ hσ₀ hσ.1
  refine ⟨u, isStronglyFinal_of_forall_filler ?_, J, hJ, h₀, hJfilt, hu.symm ▸ hh₀, fun k => ?_⟩
  · let Q : Set (C _⦋0⦌) := {d | ∀ v, q.app _ v = d → ∀ (m : ℕ)
      (f : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm u)),
      f ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const v →
        ∃ G : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm u), ∂Δ[m].ι ≫ G = f ∧
          G ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const v}
    suffices hQ : ∀ d, d ∈ Q from fun v => hQ _ v rfl
    refine hgen Q (fun d hd v hv m f hf => ?_) fun K _ h₁ d hKfilt hh₁ hK v hv => ?_
    · exact exists_filler_of_model hq le_rfl hJP hJfilt hσ₀ hσ.1 (by rw [hσq, hu]; exact hh₀) hc₀
        hc₁ hcJ (show q.app _ v ∈ S from Set.mem_of_eq_of_mem hv hd) (hS _ (hv.symm ▸ hd)) f hf
    · subst hv
      obtain ⟨hx₁, -⟩ := id hh₁
      obtain ⟨L, -, hL₁, hL⟩ := hq (⊥ : K.Subcomplex) h₁
        (fst _ _ ≫ Subcomplex.isInitialBot.to _) (SSet.const v)
        (bot_tensor_hom_ext _ _) (by rw [const_comp, hx₁])
        (Subcomplex.isInitialBot.hom_ext _ _)
      refine exists_filler_of_isColimitCocone {v | q.app _ v ∈ Q} (fun g hg => hg g rfl)
        (IsColimitCocone.of_isPullback sq hL₁ (by rw [hL]; exact hh₁)
          (by rw [hL]; exact hF K hKfilt h₁ _ hh₁)) fun k => ?_
      change q.app _ _ ∈ Q
      refine Set.mem_of_eq_of_mem ?_ (hK k)
      exact congrArg (fun φ : K ⊗ Δ[1] ⟶ C => φ.app _ ((ι₀ : K ⟶ K ⊗ Δ[1]).app _ k)) hL
  · rw [hp₀]
    have := hJP _ k.2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this

/-- **Final objects of comma categories.**  If every object of `C` is the colimit of a small
filtered diagram in a small set `S` of compact objects, finite diagrams in which have colimits
there, and `F` preserves small filtered colimits and these finite ones, then `F / e` has a
strongly final vertex. -/
theorem exists_isStronglyFinal_overObjects_of_rightExact (hC : HasSmallFillers.{w} C)
    (hE : HasSmallFillers.{w} E) (S : Set (C _⦋0⦌)) [Small.{w} S]
    (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} Cardinal.aleph0 s)
    (hgen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ C),
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K ∧ IsColimitCocone h x ∧
        ∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ S)
    (hcolim : ∀ (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)],
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K → HasColimitsOfShape K C)
    (hF : ∀ (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)],
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K → PreservesColimitsOfShape K F)
    (hfin : ∀ (N : SSet.{u}) [N.Finite] (p : N ⟶ C), (∀ k : N _⦋0⦌, p.app _ k ∈ S) →
      ∃ (h : N ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ x ∈ S ∧
        IsColimitCocone (h ≫ F) (F.app _ x))
    (e : E _⦋0⦌) : ∃ u : (overObjects F e) _⦋0⦌, IsStronglyFinal u :=
  let ⟨u, hu, _⟩ := exists_isStronglyFinal_overObjects_of_generates hC hE S hS
    (fun _ hSQ hQ x =>
      let ⟨K, _, h, hK, hh, hv⟩ := hgen x
      hQ K h x hK hh fun k => hSQ (hv k)) hcolim hF hfin e
  ⟨u, hu⟩

/-- **Right exactness on compact generators gives preservation of all colimits.** -/
theorem IsColimitCocone.map_of_rightExact (hC : HasSmallFillers.{w} C)
    (hE : HasSmallFillers.{w} E) (S : Set (C _⦋0⦌)) [Small.{w} S]
    (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} Cardinal.aleph0 s)
    (hgen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ C),
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K ∧ IsColimitCocone h x ∧
        ∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ S)
    (hcolim : ∀ (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)],
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K → HasColimitsOfShape K C)
    (hF : ∀ (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)],
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K → PreservesColimitsOfShape K F)
    (hfin : ∀ (N : SSet.{u}) [N.Finite] (p : N ⟶ C), (∀ k : N _⦋0⦌, p.app _ k ∈ S) →
      ∃ (h : N ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ x ∈ S ∧
        IsColimitCocone (h ≫ F) (F.app _ x))
    {K : SSet.{u}} {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : IsColimitCocone h x) :
    IsColimitCocone (h ≫ F) (F.app _ x) :=
  hh.map_of_overObjects
    (exists_isStronglyFinal_overObjects_of_rightExact hC hE S hS hgen hcolim hF hfin)

end InfinityCat
