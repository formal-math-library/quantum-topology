/-
Functors associated to a fibration over the 1-simplex are adjoint.
-/
import Canon.Lemmas.InfinityCat.AdjunctionCorrespondence.Basic
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.CartesianAdjunction
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel

/-!
# Functors associated to a fibration over the 1-simplex are adjoint

A map to `Δ[1]` that is a Cartesian and a coCartesian fibration gives a functor between its fibres
in each direction, and these are adjoint.  If `C` and `D` are equivalent to the fibres, a functor
`C ⟶ D` given by coCartesian edges and a functor `D ⟶ C` given by Cartesian ones correspond to them,
so that there is a unit transformation (Lurie, *Higher topos theory*, Proposition 5.2.2.8).

## Main results

* `InfinityCat.areNaturallyEquivalent_of_isCartesianEdge`: Cartesian transport is unique.
* `InfinityCat.AreAdjointFunctors.isLeftAdjoint`: associated functors are adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S K C D : SSet.{u}} {p : X ⟶ S}

/-- An edge of a fibre that is Cartesian in the total space is invertible in the fibre. -/
theorem isInvertibleEdge_fibre_of_isCartesianEdge [Quasicategory S] (hp : IsCoCartesianFibration p)
    {s : S _⦋0⦌} (e : (fibre p s : SSet.{u}) _⦋1⦌) (he : SSet.IsCartesianEdge p e.1) :
    IsInvertibleEdge (Edge.mk' e) := by
  have := hp.1
  have := SSet.JoyalHorn.innerFibration_op (F := p)
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨I⟩ := ((isCartesianEdge_iff_isCoCartesianEdge_op _).1 he).invStruct_of_degenerate
    (s := opObjEquiv.symm s) (by
      change opObjEquiv.symm (p.app _ e.1) = _
      rw [op_σ, Equiv.apply_symm_apply]
      exact congrArg opObjEquiv.symm
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp p s) (op ⦋1⦌)) e).trans
          (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => S.map f.op s) (Subsingleton.elim _ _))))
  have h : IsInvertibleEdge (Edge.mk' e.1) := (isInvertibleEdge_opEdge_iff (Edge.mk' e.1)).1
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' (opObjEquiv.symm e.1)) rfl
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩)
  exact Straightening.isInvertibleEdge_fibre hp e
    (isCoCartesianEdge_of_isInvertibleEdge hp.1 (Edge.mk' e.1) ((isInvertibleEdge_iff_edge _).1 h))

/-- **Uniqueness of transport along Cartesian edges.**  Transformations over an edge with Cartesian
components and the same end have naturally equivalent starts. -/
theorem areNaturallyEquivalent_of_isCartesianEdge [Quasicategory S] (hp : IsCoCartesianFibration p)
    {s : S _⦋0⦌} {e : (Δ[1] : SSet.{u}) ⟶ S} (he : e.app _ (stdSimplex.obj₀Equiv.symm 0) = s)
    {a b : K ⊗ Δ[1] ⟶ X} (ha : a ≫ p = snd _ _ ≫ e) (hb : b ≫ p = snd _ _ ≫ e)
    (hab : ι₁ ≫ a = ι₁ ≫ b)
    (ca : ∀ k : K _⦋0⦌, SSet.IsCartesianEdge p (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ a)))
    (cb : ∀ k : K _⦋0⦌, SSet.IsCartesianEdge p (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ b)))
    {f g : K ⟶ (fibre p s : SSet.{u})} (hf : ι₀ ≫ a = f ≫ (fibre p s).ι)
    (hg : ι₀ ≫ b = g ≫ (fibre p s).ι) : AreNaturallyEquivalent g f := by
  have := hp.1
  have h2 : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.yonedaEquiv.injective
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    exact (by decide : ∀ r : Fin 2, Fin.predAbove 0 ((2 : Fin 3).succAbove r) = 0) l
  obtain ⟨σ, h₀, h₁, hσ⟩ := exists_prism_of_cartesian (q := p) SSet.JoyalHorn.innerFibration_op
    a b hab (fun k => (isCartesianEdge_iff_isCoCartesianEdge_op _).1 (ca k))
    (snd K Δ[2] ≫ stdSimplex.σ 0 ≫ e)
    (by
      rw [ha, whiskerLeft_snd_assoc]
      exact congrArg (snd _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e)
        (CosimplicialObject.δ_comp_σ_self (X := stdSimplex.{u}) (i := (0 : Fin 2)))).trans
          (Category.id_comp e))))
    (by
      rw [hb, whiskerLeft_snd_assoc]
      exact congrArg (snd _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e)
        (CosimplicialObject.δ_comp_σ_succ (X := stdSimplex.{u}) (i := (0 : Fin 2)))).trans
          (Category.id_comp e))))
  have hw : (K ◁ stdSimplex.δ 2 ≫ σ) ≫ p = SSet.const s := by
    rw [Category.assoc, hσ, whiskerLeft_snd_assoc, reassoc_of% h2, const_comp, he, comp_const]
  let w : K ⊗ Δ[1] ⟶ (fibre p s : SSet.{u}) := Subcomplex.lift _ (range_le_fibre p s _ hw)
  have hwι : w ≫ (fibre p s).ι = K ◁ stdSimplex.δ 2 ≫ σ := Subcomplex.lift_ι _ _
  refine ⟨w, ?_, ?_, fun k => isInvertibleEdge_fibre_of_isCartesianEdge hp _ ?_⟩
  · rw [← cancel_mono (fibre p s).ι, Category.assoc, hwι, ← hg, ← h₁, ← Category.assoc,
      ← Category.assoc, ι₀_whiskerLeft_δ_two]
  · rw [← cancel_mono (fibre p s).ι, Category.assoc, hwι, ← hf, ← h₀, ← Category.assoc,
      ← Category.assoc, ι₀_whiskerLeft_δ_zero]
  · let t : X _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3, X.δ i t =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) := fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
    have key := IsCartesianEdge.first_of_triangle hp.1 t (by rw [face, h₀]; exact ca k)
      (by rw [face, h₁]; exact cb k)
    rw [face, ← hwι] at key
    exact key

/-- **Functors associated to a fibration over the 1-simplex are adjoint**: if `F` and `G` are
associated to an adjunction in the sense of Lurie, then there is a unit transformation for them. -/
theorem AreAdjointFunctors.isLeftAdjoint {F : C ⟶ D} {G : D ⟶ C} (h : AreAdjointFunctors F G) :
    IsLeftAdjoint F G := by
  obtain ⟨M, q, h₀, h₁, hcar, hco, ⟨e₀, e₁, σ, hσq, hσ₀, hσ₁, hσ⟩, -, -, τ, hτq, hτ₀, hτ₁, hτ⟩ := h
  have := hco.1
  have : Quasicategory (Δ[1] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex 1
  have := e₀.1
  let A : SSet.QCat.{u} := ⟨_, e₀.2.1⟩
  let B : SSet.QCat.{u} := ⟨_, e₁.2.1⟩
  have hid : SSet.yonedaEquiv.symm intervalEdge.edge = 𝟙 (Δ[1] : SSet.{u}) :=
    SSet.yonedaEquiv.symm_apply_apply _
  rw [hid, Category.comp_id] at hσq hτq
  obtain ⟨T, α, hα, hα₀, hα₁⟩ := hco.exists_isAssociatedFunctor intervalEdge
  have hlift : ∀ d : (fibre q (stdSimplex.obj₀Equiv.symm 1) : SSet.{u}) _⦋0⦌, ∃ e : M _⦋1⦌,
      M.δ 0 e = d.1 ∧ q.app _ e = yonedaEquiv (𝟙 Δ[1]) ∧ SSet.IsCartesianEdge q e := fun d => by
    obtain ⟨e, he₀, heq, he⟩ := hcar.2 d.1 (yonedaEquiv (𝟙 Δ[1]))
      (intervalEdge.tgt_eq.trans ((vertex_mem_fibre_iff _ _ _).1 d.2).symm)
    exact ⟨e, he₀, heq, (isCartesianEdge_iff_isCoCartesianEdge_op e).2 he⟩
  choose c hc₀ hcq hc using hlift
  obtain ⟨G', β, ⟨adj⟩, hβq, hβ₀, hβ₁, hβ⟩ := exists_adjunction_of_isCartesianEdge (p := q)
    (C := A) (D := B) (𝟙 Δ[1]) (fibre q (stdSimplex.obj₀Equiv.symm 0)).ι
    (fun g hg => ⟨Subcomplex.lift g (range_le_fibre _ _ _ hg), Subcomplex.lift_ι _ _⟩)
    (fibre q (stdSimplex.obj₀Equiv.symm 1)).ι (fibre_ι_comp q _)
    (fun g hg => ⟨Subcomplex.lift g (range_le_fibre _ _ _ hg), Subcomplex.lift_ι _ _⟩)
    (ObjectProperty.homMk T) α hα hα₀ hα₁ c hcq hc₀ hc
  have hF : AreNaturallyEquivalent (F ≫ h₁) (h₀ ≫ T) :=
    Straightening.areNaturallyEquivalent_of_transformations hco intervalEdge.tgt_eq (G := σ)
      (G' := h₀ ▷ Δ[1] ≫ α) ⟨by rw [hσq, hid, Category.comp_id], hσ⟩
      ⟨by rw [Category.assoc, hα.1, whiskerRight_snd_assoc], fun k => by
        rw [lift_whiskerRight_assoc, const_comp]
        exact hα.2 _⟩
      (by rw [hσ₀, ι₀_comp_assoc, hα₀]) (by rw [hσ₁, Category.assoc])
      (by rw [ι₁_comp_assoc, hα₁, Category.assoc])
  have hG : AreNaturallyEquivalent (G ≫ h₀) (h₁ ≫ G'.hom) :=
    areNaturallyEquivalent_of_isCartesianEdge hco (s := stdSimplex.obj₀Equiv.symm 0) (e := 𝟙 _) rfl
      (a := h₁ ▷ Δ[1] ≫ β) (b := τ)
      (by rw [Category.assoc, hβq, whiskerRight_snd_assoc]) (by rw [hτq, Category.comp_id])
      (by rw [hτ₁, ι₁_comp_assoc, hβ₁])
      (fun k => by
        rw [lift_whiskerRight_assoc, const_comp, hβ]
        exact hc _)
      (fun k => (isCartesianEdge_iff_isCoCartesianEdge_op _).2 (hτ k))
      (by rw [ι₀_comp_assoc, hβ₀, Category.assoc]) (by rw [hτ₀, Category.assoc])
  obtain ⟨G₁, ⟨adj₁⟩, hG₁⟩ := exists_rightAdjoint_square (C := ⟨C, e₀.1⟩) (D := ⟨D, e₁.1⟩)
    (ObjectProperty.homMk F) adj (ΦC := ObjectProperty.homMk h₀) (ΦD := ObjectProperty.homMk h₁)
    e₀ e₁ hF
  have := e₀.2.1
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent (f := G₁) (g := ObjectProperty.homMk G)
    (e₀.cancel_right (hG₁.trans hG.symm))
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj₁⟩
  obtain ⟨adj₂⟩ := (Adjunction.nonempty_iff_bicategory _ _).2 (a.nonempty_of_isoRight i)
  exact adj₂.isLeftAdjoint

end InfinityCat
