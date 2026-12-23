import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.Limits.ZeroSections
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Values of coCartesian sections and zero objects

The values of a full simplicial set of sections are jointly conservative.  If the transports of a
coCartesian fibration keep zero objects, so do all coCartesian edges, and then every zero object
of such a simplicial set of sections has zero values.

## Main results

* `InfinityCat.isInvertibleEdge_fullSections`
* `InfinityCat.isFibreZero_of_isCoCartesianEdge`
* `InfinityCat.isZeroVertex_fullSectionsValue`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S K : SSet.{u}} {q : X ⟶ S} {u : K ⟶ S} {P : Set (((ihom K).obj X) _⦋0⦌)}

/-- Zero objects are kept by invertible edges. -/
theorem isZeroVertex_of_invStruct [Quasicategory X] {x y : X _⦋0⦌} (hx : IsZeroVertex X x)
    {e : Edge x y} (I : e.InvStruct) : IsZeroVertex X y :=
  ⟨((isStronglyInitial_of_isHomInitial hx.1).of_invStruct I).isHomInitial,
    (isStronglyFinal_iff_isHomTerminal y).1 (IsStronglyFinal.of_edge_from
      ((isStronglyFinal_iff_isHomTerminal x).2 hx.2) (isInvertibleEdge_of_invStruct I))⟩

/-- Full simplicial sets of sections of an inner fibration are quasicategories. -/
theorem quasicategory_fullSections_of_quasicategory [Quasicategory S] [InnerFibration q] :
    Quasicategory (fullSections q u P : SSet.{u}) :=
  haveI : Quasicategory (sections q u : SSet.{u}) := inferInstance
  quasicategory_inf_fullSubcomplex _ _

/-- The value of a section, as a vertex. -/
theorem fullSectionsValue_app_val (k : K _⦋0⦌) (x : (fullSections q u P : SSet.{u}) _⦋0⦌) :
    ((fullSectionsValue q u P k).app _ x).1 = ((homVertexEquiv K X).symm x.1).app _ k := by
  rw [show x.1 = (Subcomplex.homOfLE (inf_le_left : fullSections q u P ≤ sections q u) ≫
      (sections q u).ι).app _ x from rfl,
    homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_natural_left]
  refine congrArg (fun w => (MonoidalClosed.uncurry (sections q u).ι).app (op ⦋0⦌) w) ?_
  exact Prod.ext (const_app_vertex (X := (sections q u : SSet.{u})) k
      ((Subcomplex.homOfLE (inf_le_left : fullSections q u P ≤ sections q u)).app _ x))
    (congrArg ((Subcomplex.homOfLE (inf_le_left : fullSections q u P ≤ sections q u)).app _)
      (const_app_vertex x k).symm)

/-- **The values of sections are jointly conservative.** -/
theorem isInvertibleEdge_fullSections [Quasicategory S] [InnerFibration q]
    {x y : (fullSections q u P : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (he : ∀ k : K _⦋0⦌, IsInvertibleEdge (e.map (fullSectionsValue q u P k))) :
    IsInvertibleEdge e := by
  have : Quasicategory X := quasicategory_of_innerFibration q
  refine isInvertibleEdge_subcomplex ((ihom K).map q) (fullSections q u P) e
    (s := homVertexEquiv K S u) ?_ (fun {n} a ha hv => ⟨?_, fun v => ?_⟩) ?_
  · exact (congrArg (fun φ : (sections q u : SSet.{u}) ⟶ _ => φ.app (op ⦋1⦌) ⟨e.edge.1, e.edge.2.1⟩)
      (fibre_ι_comp _ _)).trans
        (congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
          ((ihom K).obj S).map ψ.op (homVertexEquiv K S u)) (Subsingleton.elim _ _))
  · refine (range_le_fibre _ _ (SSet.yonedaEquiv.symm a) ?_) _
      ⟨SSet.yonedaEquiv (𝟙 _), SSet.yonedaEquiv_symm_app_id a⟩
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ha]
    rfl
  · rcases hv v with h | h <;> rw [h]
    · exact (vertex_mem_fullSubcomplex_iff _).1 x.2.2
    · exact (vertex_mem_fullSubcomplex_iff _).1 y.2.2
  · refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_components _ fun k => ?_)
    have h := (isInvertibleEdge_iff_edge _).1 ((he k).map (fibre q (u.app _ k)).ι)
    refine cast (congrArg X.IsInvertibleEdge ?_) h
    exact congrArg (fun φ : (fullSections q u P : SSet.{u}) ⟶ X => φ.app _ e.edge) (by
      ext d a
      rfl : fullSectionsValue q u P k ≫ (fibre q (u.app _ k)).ι =
        (fullSections q u P).ι ≫ SSet.evalAt X k)

/-- **CoCartesian edges keep fibrewise zero objects** when some associated functors do. -/
theorem isFibreZero_of_isCoCartesianEdge [Quasicategory S] (hq : IsCoCartesianFibration q)
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      ∀ v, IsZeroVertex (fibre q s : SSet.{u}) v → IsZeroVertex (fibre q t : SSet.{u}) (F.app _ v))
    (e : X _⦋1⦌) (he : IsCoCartesianEdge q e) (h₁ : IsFibreZero q (X.δ 1 e)) :
    IsFibreZero q (X.δ 0 e) := by
  have := hq.1
  obtain ⟨s', v, hv, hv'⟩ := h₁
  let f : Edge (S.δ 1 (q.app _ e)) (S.δ 0 (q.app _ e)) := Edge.mk (q.app _ e) rfl rfl
  obtain rfl : s' = S.δ 1 (q.app _ e) := by
    rw [← (vertex_mem_fibre_iff q s' v.1).1 v.2, hv', δ_naturality_apply]
  obtain ⟨F, ⟨Φ, ⟨hΦq, hΦe⟩, hΦ₀, hΦ₁⟩, hF₀⟩ := hF f
  let a : X _⦋1⦌ := SSet.yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ Φ)
  have hav : ∀ i : Fin 2, X.δ i.rev a =
      Φ.app _ (v, stdSimplex.obj₀Equiv.symm i) := fun i => by
    refine ((congrArg (X.δ i.rev) rfl).trans (yonedaEquiv_δ_comp _ _).symm).trans ?_
    refine (SSet.yonedaEquiv_comp _ _).trans (congrArg (Φ.app _) (Prod.ext ?_ ?_))
    · exact const_app_vertex (X := (Δ[1] : SSet.{u})) v (stdSimplex.obj₀Equiv.symm i)
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      fin_cases i <;> fin_cases l <;> rfl
  have ha₁ : X.δ 1 e = X.δ 1 a := hv'.symm.trans (Eq.trans
    (congrArg (fun φ : (fibre q _ : SSet.{u}) ⟶ X => φ.app (op ⦋0⦌) v) hΦ₀).symm (hav 0).symm)
  have haq : q.app _ a = q.app _ e := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hΦq, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
    rfl
  have hha : IsCoCartesianEdge q a := hΦe v
  obtain ⟨σ₀, h01, h02⟩ := exists_horn_two_zero a e ha₁
  obtain ⟨σ, hσ, hσq⟩ := hha 0 σ₀ (SSet.stdSimplex.σ 1 ≫ SSet.yonedaEquiv.symm (q.app _ e))
    (horn₂₀.isPushout.hom_ext
      (by
        rw [← Category.assoc, h01, horn.ι_ι_assoc, yonedaEquiv_symm_comp, haq]
        exact (SSet.stdSimplex.δ_comp_σ_succ_assoc (i := (1 : Fin 2)) _).symm)
      (by
        rw [← Category.assoc, h02, horn.ι_ι_assoc, yonedaEquiv_symm_comp]
        exact (SSet.stdSimplex.δ_comp_σ_self_assoc (i := (1 : Fin 2)) _).symm))
    (by
      refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv h01).trans (Equiv.apply_symm_apply _ a))
      refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
      exact congrArg (σ₀.app _) (Subtype.ext
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))
  let T := SSet.yonedaEquiv σ
  have hT : ∀ i : Fin 3, X.δ i T = SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ σ) :=
    fun i => (yonedaEquiv_δ_comp _ _).symm
  have hT₂ : X.δ 2 T = a := by
    rw [hT, ← horn.ι_ι_assoc, hσ]
    exact (congrArg SSet.yonedaEquiv h01).trans (Equiv.apply_symm_apply _ a)
  have hT₁ : X.δ 1 T = e := by
    rw [hT, ← horn.ι_ι_assoc, hσ]
    exact (congrArg SSet.yonedaEquiv h02).trans (Equiv.apply_symm_apply _ e)
  let t := S.δ 0 (q.app _ e)
  have hb : X.δ 0 T ∈ (fibre q t).obj (op ⦋1⦌) := by
    refine (range_le_fibre q t (SSet.stdSimplex.δ 0 ≫ σ) ?_) _
      ⟨SSet.yonedaEquiv (𝟙 _), (hT 0).symm⟩
    rw [Category.assoc, hσq, ← Category.assoc]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp]
    refine Eq.trans ?_ (congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => S.map ψ.op t)
      (Subsingleton.elim (SimplexCategory.σ 0) _))
    change _ = S.map _ (S.map _ (q.app _ e))
    rw [← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ => S.map ψ.op (q.app _ e)) ?_
    ext i : 3
    fin_cases i <;> rfl
  let b : Edge (X := (fibre q t : SSet.{u}))
      ⟨X.δ 1 (X.δ 0 T), (fibre q t).map (SimplexCategory.δ 1).op hb⟩
      ⟨X.δ 0 (X.δ 0 T), (fibre q t).map (SimplexCategory.δ 0).op hb⟩ := Edge.mk ⟨_, hb⟩ rfl rfl
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre b
    (IsCoCartesianEdge.second_of_triangle hq.1 T (hT₂.symm ▸ hha) (hT₁.symm ▸ he))
  refine ⟨t, _, isZeroVertex_of_invStruct ?_ I, ?_⟩
  · refine (congrArg (IsZeroVertex _) (Subtype.ext ?_)).mpr (hF₀ v hv)
    refine Eq.trans ?_ (congrArg (fun φ : (fibre q _ : SSet.{u}) ⟶ X => φ.app (op ⦋0⦌) v) hΦ₁)
    refine (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) T).symm.trans ?_
    refine (congrArg (X.δ 0) hT₂).trans ?_
    exact hav 1
  · change X.δ 0 (X.δ 0 T) = X.δ 0 e
    rw [← hT₁]
    exact δ_comp_δ_self_apply (i := (0 : Fin 2)) T

/-- A zero object of a full simplicial set of sections has zero values when one of its zero
objects has. -/
theorem isZeroVertex_fullSectionsValue [Quasicategory S] [InnerFibration q]
    {z v : (fullSections q u P : SSet.{u}) _⦋0⦌}
    (hz : IsZeroVertex (fullSections q u P : SSet.{u}) z)
    (hzk : ∀ k, IsZeroVertex (fibre q (u.app _ k) : SSet.{u}) ((fullSectionsValue q u P k).app _ z))
    (hv : IsZeroVertex (fullSections q u P : SSet.{u}) v) (k : K _⦋0⦌) :
    IsZeroVertex (fibre q (u.app _ k) : SSet.{u}) ((fullSectionsValue q u P k).app _ v) := by
  have := quasicategory_fullSections_of_quasicategory (q := q) (u := u) (P := P)
  have hz' := (isStronglyFinal_iff_isHomTerminal z).2 hz.2
  have hv' := (isStronglyFinal_iff_isHomTerminal v).2 hv.2
  obtain ⟨e⟩ := hv'.nonempty_edge z
  obtain ⟨I⟩ := (hz'.isInvertibleEdge hv' e).nonempty_invStruct
  exact isZeroVertex_of_invStruct (hzk k) (I.map (fullSectionsValue q u P k))

/-- A fibrewise zero value is a zero object of its fibre. -/
theorem IsFibreZero.isZeroVertex {s : S _⦋0⦌} {v : (fibre q s : SSet.{u}) _⦋0⦌}
    (h : IsFibreZero q v.1) : IsZeroVertex (fibre q s : SSet.{u}) v := by
  obtain ⟨t, w, hw, hwv⟩ := h
  obtain rfl : t = s := by
    rw [← (vertex_mem_fibre_iff q t w.1).1 w.2, hwv, (vertex_mem_fibre_iff q s v.1).1 v.2]
  exact (Subtype.ext hwv : w = v) ▸ hw

end InfinityCat
