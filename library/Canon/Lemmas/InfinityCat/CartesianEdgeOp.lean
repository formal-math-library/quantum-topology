import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.CartesianAdjunction
import Canon.Lemmas.InfinityCat.NerveFibre
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# Opposites of Cartesian and coCartesian edges, and transport with Cartesian lifts

Passing to opposite simplicial sets exchanges horns of first and of last index, hence coCartesian
and Cartesian edges.  If a map has Cartesian lifts, its associated functors have right adjoints,
so they preserve colimits (Lurie, *Higher topos theory*, Corollary 5.2.2.5).

## Main results

* `InfinityCat.isCoCartesianEdge_op_of_isCartesianEdge`,
  `InfinityCat.isCartesianEdge_op_of_isCoCartesianEdge`: the exchange.
* `InfinityCat.exists_adjunction_associatedFunctor`: right adjoints of associated functors.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A lifting problem against a horn, moved to the horn of reversed index by passing to
opposites. -/
theorem exists_lift_horn_of_op {n : ℕ} (i : Fin (n + 3))
    (σ₀ : (Λ[n + 2, i.rev] : SSet.{u}) ⟶ X.op) (τ : Δ[n + 2] ⟶ S.op)
    (w : σ₀ ≫ opFunctor.map p = (Λ[n + 2, i.rev] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ τ)
    (h : ∀ (σ₁ : (Λ[n + 2, i] : SSet.{u}) ⟶ X) (τ₁ : Δ[n + 2] ⟶ S),
      σ₁ ≫ p = (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ τ₁ →
      (∀ (a : (Λ[n + 2, i] : SSet.{u}) _⦋1⦌) (b : (Λ[n + 2, i.rev] : SSet.{u}) _⦋1⦌),
        b.1 0 = (a.1 1).rev → b.1 1 = (a.1 0).rev →
        opObjEquiv.symm (σ₁.app _ a) = σ₀.app _ b) →
      ∃ L : Δ[n + 2] ⟶ X,
        (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ L = σ₁ ∧ L ≫ p = τ₁) :
    ∃ L : Δ[n + 2] ⟶ X.op,
      (Λ[n + 2, i.rev] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ L = σ₀ ∧
        L ≫ opFunctor.map p = τ := by
  have : opFunctor.{u}.Full := opEquivalence.full_functor
  have : opFunctor.{u}.Faithful := opEquivalence.faithful_functor
  let φ := JoyalHorn.opHornArrowIso.{u} i
  obtain ⟨σ₁, hσ₁⟩ := opFunctor.map_surjective (φ.hom.left ≫ σ₀)
  obtain ⟨τ₁, hτ₁⟩ := opFunctor.map_surjective (φ.hom.right ≫ τ)
  have hι : φ.hom.left ≫ (Λ[n + 2, i.rev] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι =
      opFunctor.map (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ φ.hom.right := φ.hom.w
  have w₁ : σ₁ ≫ p = (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ τ₁ :=
    opFunctor.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, hσ₁, hτ₁, Category.assoc, w, reassoc_of% hι])
  obtain ⟨L, hLι, hLp⟩ := h σ₁ τ₁ w₁ fun a b hb₀ hb₁ => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hσ₁ _)
      (opObjEquiv.symm a : (Λ[n + 2, i] : SSet.{u}).op _⦋1⦌)).trans
        (congrArg (σ₀.app _) (Subtype.ext (SSet.stdSimplex.ext _ _ fun j => ?_)))
    fin_cases j
    · exact hb₀.symm
    · exact hb₁.symm
  refine ⟨φ.inv.right ≫ opFunctor.map L, ?_, ?_⟩
  · rw [← cancel_epi φ.hom.left, reassoc_of% hι,
      show φ.hom.right ≫ φ.inv.right ≫ opFunctor.map L = opFunctor.map L from
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ opFunctor.map L)
          (Arrow.hom_inv_id_right φ)).trans (Category.id_comp _)),
      ← Functor.map_comp, hLι, hσ₁]
  · rw [Category.assoc, ← Functor.map_comp, hLp, hτ₁,
      show φ.inv.right ≫ φ.hom.right ≫ τ = τ from (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ τ) (Arrow.inv_hom_id_right φ)).trans (Category.id_comp _))]

/-- An edge of a horn whose vertices are given. -/
theorem exists_horn_edge_val {n : ℕ} (i : Fin (n + 3)) (x y : Fin (n + 3)) (hxy : x ≤ y)
    (hi : x = i ∨ y = i) :
    ∃ a : (Λ[n + 2, i] : SSet.{u}) _⦋1⦌, a.1 0 = x ∧ a.1 1 = y := by
  refine ⟨horn.edge (n + 2) i x y hxy ?_, rfl, rfl⟩
  rcases hi with rfl | rfl
  · simpa using (Finset.card_le_two (a := x) (b := y)).trans (by omega)
  · rw [Finset.insert_comm, show ({y, y} : Finset (Fin (n + 3))) = {y} by simp]
    exact (Finset.card_le_two (a := x) (b := y)).trans (by omega)

/-- The opposite of a Cartesian edge is coCartesian. -/
theorem isCoCartesianEdge_op_of_isCartesianEdge {e : X _⦋1⦌} (he : SSet.IsCartesianEdge p e) :
    IsCoCartesianEdge (opFunctor.map p) (opObjEquiv.symm e) := by
  intro n σ₀ τ w hd
  suffices key : ∀ i : Fin (n + 3), i = (Fin.last (n + 2)).rev →
      ∀ σ : (Λ[n + 2, i] : SSet.{u}) ⟶ X.op,
        σ ≫ opFunctor.map p = (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ τ →
        (∀ b : (Λ[n + 2, i] : SSet.{u}) _⦋1⦌, (b.1 0).val = 0 → (b.1 1).val = 1 →
          σ.app _ b = opObjEquiv.symm e) →
        ∃ L : Δ[n + 2] ⟶ X.op,
          (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ L = σ ∧
            L ≫ opFunctor.map p = τ from
    key 0 (Fin.rev_last _).symm σ₀ w fun b h0 h1 => (congrArg (σ₀.app _) (Subtype.ext
      (SSet.stdSimplex.ext _ _ fun j => Fin.ext (by
        fin_cases j
        · exact h0
        · exact h1)))).trans hd
  clear w hd σ₀
  rintro _ rfl σ₀ w hd
  refine exists_lift_horn_of_op _ σ₀ τ w fun σ₁ τ₁ w₁ hσ => ?_
  obtain ⟨b, hb₀, hb₁⟩ := exists_horn_edge_val.{u} (Fin.last (n + 2)).rev
    (Fin.last (n + 2)).rev (Fin.last (n + 1)).castSucc.rev
    (Fin.rev_le_rev.2 (Fin.le_last _)) (Or.inl rfl)
  have sq : CommSq σ₁ Λ[n + 2, Fin.last (n + 2)].ι p τ₁ := ⟨w₁⟩
  have := he n σ₁ τ₁ ?_ sq
  · exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  · refine opObjEquiv.symm.injective ((hσ _ b ?_ ?_).trans (hd b ?_ ?_))
    · exact hb₀
    · exact hb₁
    · rw [hb₀]
      simp
    · rw [hb₁]
      simp [Fin.val_rev]

/-- The opposite of a coCartesian edge is Cartesian. -/
theorem isCartesianEdge_op_of_isCoCartesianEdge {e : X _⦋1⦌} (he : IsCoCartesianEdge p e) :
    SSet.IsCartesianEdge (opFunctor.map p) (opObjEquiv.symm e) := by
  intro n σ₀ τ hd sq
  suffices key : ∀ i : Fin (n + 3), i = (0 : Fin (n + 3)).rev →
      ∀ σ : (Λ[n + 2, i] : SSet.{u}) ⟶ X.op,
        σ ≫ opFunctor.map p = (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ τ →
        (∀ b : (Λ[n + 2, i] : SSet.{u}) _⦋1⦌, (b.1 0).val = n + 1 → (b.1 1).val = n + 2 →
          σ.app _ b = opObjEquiv.symm e) →
        ∃ L : Δ[n + 2] ⟶ X.op,
          (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ L = σ ∧
            L ≫ opFunctor.map p = τ by
    obtain ⟨L, hL, hLp⟩ := key (Fin.last (n + 2)) (Fin.rev_zero _).symm σ₀ sq.w
      fun b h0 h1 => (congrArg (σ₀.app _) (Subtype.ext
        (SSet.stdSimplex.ext _ _ fun j => Fin.ext (by
          fin_cases j
          · exact h0
          · exact h1)))).trans hd
    exact ⟨⟨⟨L, hL, hLp⟩⟩⟩
  clear sq hd σ₀
  rintro _ rfl σ₀ w hd
  refine exists_lift_horn_of_op _ σ₀ τ w fun σ₁ τ₁ w₁ hσ => ?_
  obtain ⟨b, hb₀, hb₁⟩ := exists_horn_edge_val.{u} (0 : Fin (n + 3)).rev
    (1 : Fin (n + 3)).rev (0 : Fin (n + 3)).rev (Fin.rev_le_rev.2 (Fin.zero_le _)) (Or.inr rfl)
  refine he n σ₁ τ₁ w₁ (opObjEquiv.symm.injective ((hσ (hornInitialEdge n) b hb₀ hb₁).trans
    (hd b ?_ ?_)))
  · rw [hb₀]
    simp [Fin.val_rev]
  · rw [hb₁]
    simp

variable [InnerFibration p]

/-- **An associated functor has a right adjoint when there are Cartesian lifts.** -/
theorem exists_adjunction_associatedFunctor {s t : S _⦋0⦌} (f : Edge s t)
    (hC : Quasicategory (fibre p s : SSet.{u})) (hD : Quasicategory (fibre p t : SSet.{u}))
    (T : (fibre p s : SSet.{u}) ⟶ fibre p t) (hT : IsAssociatedFunctor p f T)
    (hlift : ∀ y : X _⦋0⦌, p.app _ y = t →
      ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ p.app _ e = f.edge ∧ SSet.IsCartesianEdge p e) :
    ∃ G : (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ ⟨_, hC⟩, Nonempty (Adjunction
      (ObjectProperty.homMk T : (⟨_, hC⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD⟩) G) := by
  obtain ⟨h, hh, hh₀, hh₁⟩ := hT
  let e : (Δ[1] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm f.edge
  have he₀ : e.app _ (stdSimplex.obj₀Equiv.symm 0) = s :=
    (yonedaEquiv_symm_app_zero _).trans f.src_eq
  have he₁ : e.app _ (stdSimplex.obj₀Equiv.symm 1) = t :=
    (yonedaEquiv_symm_app_one _).trans f.tgt_eq
  choose q hq₀ hqp hq using fun d : (fibre p t : SSet.{u}) _⦋0⦌ =>
    hlift d.1 ((vertex_mem_fibre_iff _ _ _).1 d.2)
  obtain ⟨G, -, hadj, -⟩ := exists_adjunction_of_isCartesianEdge (p := p) (C := ⟨_, hC⟩)
    (D := ⟨_, hD⟩) e (fibre p s).ι
    (fun g hg => ⟨Subcomplex.lift g (range_le_fibre _ _ _ (hg.trans (congrArg SSet.const he₀))),
      Subcomplex.lift_ι _ _⟩)
    (fibre p t).ι ((fibre_ι_comp p t).trans (congrArg SSet.const he₁.symm))
    (fun g hg => ⟨Subcomplex.lift g (range_le_fibre _ _ _ (hg.trans (congrArg SSet.const he₁))),
      Subcomplex.lift_ι _ _⟩)
    (ObjectProperty.homMk T) h
    (by rw [Equiv.apply_symm_apply]; exact hh) hh₀ hh₁
    q (fun d => (hqp d).trans (Equiv.apply_symm_apply _ _).symm) hq₀ hq
  exact ⟨G, hadj⟩

/-- An associated functor preserves small colimits when there are Cartesian lifts. -/
theorem preservesSmallColimits_associatedFunctor {s t : S _⦋0⦌} (f : Edge s t)
    (hC : Quasicategory (fibre p s : SSet.{u})) (hD : Quasicategory (fibre p t : SSet.{u}))
    (T : (fibre p s : SSet.{u}) ⟶ fibre p t) (hT : IsAssociatedFunctor p f T)
    (hlift : ∀ y : X _⦋0⦌, p.app _ y = t →
      ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ p.app _ e = f.edge ∧ SSet.IsCartesianEdge p e) :
    SSet.PreservesSmallColimits.{w} T := by
  obtain ⟨G, ⟨a⟩⟩ := exists_adjunction_associatedFunctor f hC hD T hT hlift
  exact fun _ _ _ _ hc => a.mapsToColimit hc

end InfinityCat
