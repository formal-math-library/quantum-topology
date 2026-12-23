import Canon.Lemmas.InfinityCat.AssociatedValue
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.MarkedDescent.ValuedSections
import Canon.Lemmas.InfinityCat.StableSections.CoCartesianSections
import Canon.Lemmas.InfinityCat.ZeroColimit

/-!
# Values that vanish on a set of points

For a coCartesian fibration `q : E ⟶ S`, a map `v : K ⟶ S` and a set `U` of vertices of `K`, the
objects over a vertex of `K` all whose transports along edges into `U` are zero.  They are closed
under coCartesian edges over `K` and under colimits in each fibre, and a coCartesian section has
its values among them exactly when it is zero at the vertices of `U`.

## Main definitions and results

* `InfinityCat.MarkedPair.vanishingValues`
* `InfinityCat.MarkedPair.mem_vanishingValues_iff`: the test by associated functors.
* `InfinityCat.MarkedPair.vanishingValues_coCartesian`: closure under transport.
* `InfinityCat.MarkedPair.vanishingValues_colimit`: closure under colimits.
* `InfinityCat.MarkedPair.mem_vanishingValues_of_iso`: closure under isomorphism.
* `InfinityCat.MarkedPair.mem_valuesIn_vanishingValues_iff`: the sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {E S K L : SSet.{u}} {q : E ⟶ S} [Quasicategory S]

omit [Quasicategory S] in
/-- An object of a fibre is zero in its fibre exactly when it is a zero object of it. -/
theorem isFibreZero_iff_isZeroVertex {s : S _⦋0⦌} (w : (fibre q s : SSet.{u}) _⦋0⦌) :
    IsFibreZero q w.1 ↔ IsZeroVertex (fibre q s : SSet.{u}) w := by
  refine ⟨fun ⟨s', w', hw', e⟩ => ?_, fun h => ⟨s, w, h, rfl⟩⟩
  obtain rfl : s' = s := ((vertex_mem_fibre_iff q s' _).1 w'.2).symm.trans
    ((congrArg (q.app _) e).trans ((vertex_mem_fibre_iff q s _).1 w.2))
  obtain rfl : w' = w := Subtype.ext e
  exact hw'

/-- The target of a coCartesian edge is zero in its fibre exactly when the value of an associated
functor at the source is a zero object. -/
theorem IsAssociatedFunctor.isFibreZero_iff (hq : IsCoCartesianFibration q) {s t : S _⦋0⦌}
    {f : SSet.Edge s t} {F : (fibre q s : SSet.{u}) ⟶ fibre q t}
    (hF : IsAssociatedFunctor q f F) (x : (fibre q s : SSet.{u}) _⦋0⦌) {e : E _⦋1⦌}
    (he : IsCoCartesianEdge q e) (hqe : q.app _ e = f.edge) (h₁ : E.δ 1 e = x.1) :
    IsFibreZero q (E.δ 0 e) ↔ IsZeroVertex (fibre q t : SSet.{u}) (F.app _ x) := by
  have := hq.1
  have : Quasicategory (fibre q t : SSet.{u}) := quasicategory_fibre q t
  let y : (fibre q t : SSet.{u}) _⦋0⦌ := ⟨E.δ 0 e, (vertex_mem_fibre_iff q t _).2
    ((δ_naturality_apply q 0 e).trans ((congrArg (S.δ 0) hqe).trans f.tgt_eq))⟩
  obtain ⟨i⟩ := hF.nonempty_hoObj_iso hq x he hqe h₁ (y := y) rfl
  exact (isFibreZero_iff_isZeroVertex y).trans
    ⟨isZeroVertex_of_iso i.symm, isZeroVertex_of_iso i⟩

namespace MarkedPair

variable (q) in
/-- The objects over the vertices of `K` whose transports along edges into `U` are zero. -/
def vanishingValues (v : K ⟶ S) (U : Set (K _⦋0⦌)) (y : K _⦋0⦌) : Set (E _⦋0⦌) :=
  {z | ∀ y' ∈ U, ∀ (g : SSet.Edge y y') (e : E _⦋1⦌), IsCoCartesianEdge q e →
    q.app _ e = v.app _ g.edge → E.δ 1 e = z → IsFibreZero q (E.δ 0 e)}

variable {v : K ⟶ S} {U : Set (K _⦋0⦌)}

/-- An object vanishes on `U` exactly when the associated functors of the edges into `U` send it
to zero objects. -/
theorem mem_vanishingValues_iff (hq : IsCoCartesianFibration q) {y : K _⦋0⦌}
    (x : (fibre q (v.app _ y) : SSet.{u}) _⦋0⦌) :
    x.1 ∈ vanishingValues q v U y ↔ ∀ y' ∈ U, ∀ (g : SSet.Edge y y')
      (F : (fibre q (v.app _ y) : SSet.{u}) ⟶ fibre q (v.app _ y')),
        IsAssociatedFunctor q (g.map v) F →
          IsZeroVertex (fibre q (v.app _ y') : SSet.{u}) (F.app _ x) := by
  refine ⟨fun h y' hy' g F hF => ?_, fun h y' hy' g e he hqe h₁ => ?_⟩
  · obtain ⟨e, h₁, hqe, he⟩ := hq.2 x.1 (g.map v).edge
      ((g.map v).src_eq.trans ((vertex_mem_fibre_iff q _ _).1 x.2).symm)
    exact (hF.isFibreZero_iff hq x he hqe h₁).1 (h y' hy' g e he hqe h₁)
  · obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor (g.map v)
    exact (hF.isFibreZero_iff hq x he hqe h₁).2 (h y' hy' g F hF)

/-- **The objects that vanish on `U` are closed under coCartesian edges.** -/
theorem vanishingValues_coCartesian [Quasicategory K] (hq : IsCoCartesianFibration q)
    (h : K _⦋1⦌) (e : E _⦋1⦌) (he : IsCoCartesianEdge q e) (hqe : q.app _ e = v.app _ h)
    (hs : E.δ 1 e ∈ vanishingValues q v U (K.δ 1 h)) :
    E.δ 0 e ∈ vanishingValues q v U (K.δ 0 h) := by
  intro y' hy' g e' he' hqe' h₁'
  have := hq.1
  obtain ⟨c, ⟨σ⟩⟩ := exists_compStruct (SSet.Edge.mk h rfl rfl) g
  obtain ⟨e'', h₁, hqe'', he''⟩ := hq.2 (E.δ 1 e) (v.app _ c.edge) (by
    rw [← δ_naturality_apply, c.src_eq, δ_naturality_apply q 1 e, hqe, ← δ_naturality_apply])
  obtain ⟨T, hT₂, hT₁, hTq⟩ := he.exists_two_simplex e'' h₁ (v.app _ σ.simplex)
    (by rw [← δ_naturality_apply, σ.d₂]; exact hqe.symm)
    (by rw [← δ_naturality_apply, σ.d₁]; exact hqe''.symm)
  have hd : IsCoCartesianEdge q (E.δ 0 T) :=
    IsCoCartesianEdge.second_of_triangle hq.1 T (hT₂.symm ▸ he) (hT₁.symm ▸ he'')
  have hdq : q.app _ (E.δ 0 T) = v.app _ g.edge := by
    rw [δ_naturality_apply, hTq, ← δ_naturality_apply, σ.d₀]
  have hds : E.δ 1 (E.δ 0 T) = E.δ 0 e :=
    (E.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) T).symm.trans
      (congrArg (E.δ 0) hT₂)
  have hdt : E.δ 0 (E.δ 0 T) = E.δ 0 e'' :=
    (E.δ_comp_δ_self_apply (i := (0 : Fin 2)) T).trans (congrArg (E.δ 0) hT₁)
  have hz : IsFibreZero q (E.δ 0 (E.δ 0 T)) := hdt ▸ hs y' hy' c e'' he'' hqe'' h₁
  let x : (fibre q (v.app _ (K.δ 0 h)) : SSet.{u}) _⦋0⦌ := ⟨E.δ 0 e,
    (vertex_mem_fibre_iff q _ _).2 (by rw [δ_naturality_apply, hqe, ← δ_naturality_apply])⟩
  obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor (g.map v)
  exact (hF.isFibreZero_iff hq x he' hqe' h₁').2 ((hF.isFibreZero_iff hq x hd hdq hds).1 hz)

/-- **The objects that vanish on `U` are closed under colimits in each fibre** when transports
preserve them. -/
theorem vanishingValues_colimit (hq : IsCoCartesianFibration q)
    (hfib : ∀ s, ∃ w, IsZeroVertex (fibre q s : SSet.{u}) w)
    (hF : ∀ {s t : S _⦋0⦌} (f : SSet.Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape L F)
    (c : K _⦋0⦌) (h : L ⊗ Δ[1] ⟶ (fibre q (v.app _ c) : SSet.{u}))
    (x : (fibre q (v.app _ c) : SSet.{u}) _⦋0⦌) (hx : IsColimitCocone h x)
    (hl : ∀ l, ((ι₀ ≫ h).app _ l).1 ∈ vanishingValues q v U c) :
    x.1 ∈ vanishingValues q v U c := by
  intro y' hy' g e he hqe h₁
  obtain ⟨F, hFa, hFp⟩ := hF (g.map v)
  have := hq.1
  have : Quasicategory (fibre q (v.app _ y') : SSet.{u}) := quasicategory_fibre q _
  refine (hFa.isFibreZero_iff hq x he hqe h₁).2
    (isZeroVertex_of_isColimitCocone (hFp h x hx) (hfib _) fun l => ?_)
  exact (mem_vanishingValues_iff hq _).1 (hl l) y' hy' g F hFa

/-- Objects of a fibre isomorphic to one that vanishes on `U` vanish on `U`. -/
theorem mem_vanishingValues_of_iso (hq : IsCoCartesianFibration q) {y : K _⦋0⦌} {s : S _⦋0⦌}
    (hs : s = v.app _ y) {p p' : (fibre q s : SSet.{u}) _⦋0⦌}
    (i : Nonempty (hoObj p ≅ hoObj p')) (hp : p.1 ∈ vanishingValues q v U y) :
    p'.1 ∈ vanishingValues q v U y := by
  subst hs
  refine (mem_vanishingValues_iff hq p').2 fun y' hy' g F hF => ?_
  have := hq.1
  have : Quasicategory (fibre q (v.app _ y') : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨j⟩ := i.map fun i => ((hoFunctor.map F).toFunctor.mapIso (X := hoObj p) (Y := hoObj p') i :
    hoObj (F.app _ p) ≅ hoObj (F.app _ p'))
  exact isZeroVertex_of_iso j ((mem_vanishingValues_iff hq p).1 hp y' hy' g F hF)

/-- A member over a vertex of `U` is zero in its fibre. -/
theorem isFibreZero_of_mem_vanishingValues (hq : InnerFibration q) {y : K _⦋0⦌} (hy : y ∈ U)
    {z : E _⦋0⦌} (hz : q.app _ z = v.app _ y) (h : z ∈ vanishingValues q v U y) :
    IsFibreZero q z := by
  have := h y hy (SSet.Edge.id y) (E.σ 0 z) (isCoCartesianEdge_σ hq z)
    (by rw [σ_naturality_apply, hz, ← σ_naturality_apply]; rfl)
    (δ_comp_σ_succ_apply (i := (0 : Fin 1)) z)
  exact (congrArg (IsFibreZero q) (δ_comp_σ_self_apply (i := (0 : Fin 1)) z)).mp this

/-- The values of a section at the vertices of `U` control the values that vanish on `U`. -/
theorem forall_mem_vanishingValues_iff (hq : IsCoCartesianFibration q) {s : K ⟶ E}
    (hs : s ≫ q = v) (hc : ∀ g : K _⦋1⦌, IsCoCartesianEdge q (s.app _ g)) :
    (∀ b, s.app _ b ∈ vanishingValues q v U b) ↔ ∀ b ∈ U, IsFibreZero q (s.app _ b) := by
  have hsv : ∀ {n : SimplexCategoryᵒᵖ} (a : K.obj n), q.app _ (s.app _ a) = v.app _ a :=
    fun a => ConcreteCategory.congr_hom (NatTrans.congr_app hs _) a
  refine ⟨fun h b hb => isFibreZero_of_mem_vanishingValues hq.1 hb (hsv b) (h b),
    fun h b y' hy' g e he hqe h₁ => ?_⟩
  obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor (g.map v)
  let w : (fibre q (v.app _ b) : SSet.{u}) _⦋0⦌ := ⟨s.app _ b,
    (vertex_mem_fibre_iff q _ _).2 (hsv b)⟩
  refine (hF.isFibreZero_iff hq w he hqe h₁).2 ((hF.isFibreZero_iff hq w (hc g.edge) (hsv g.edge)
    ((δ_naturality_apply s 1 g.edge).symm.trans (congrArg (s.app _) g.src_eq))).1 ?_)
  rw [← δ_naturality_apply, g.tgt_eq]
  exact h y' hy'

/-- **A section has values vanishing on `U` exactly when it is zero at the vertices of `U`.** -/
theorem mem_valuesIn_vanishingValues_iff (hq : IsCoCartesianFibration q)
    (x : (sectionsOver q v) _⦋0⦌) :
    x ∈ valuesIn q (vanishingValues q v U) (𝟙 K) v ↔
      ∀ b ∈ U, IsFibreZero q ((InfinityCat.sectionsAt.value q _ _ x).app _ b) :=
  forall_mem_vanishingValues_iff hq
    ((InfinityCat.sectionsAt.value_comp x).trans (baseAt_fst v))
    (InfinityCat.sectionsAt.isCoCartesianEdge_value x)

end MarkedPair

end InfinityCat

end
