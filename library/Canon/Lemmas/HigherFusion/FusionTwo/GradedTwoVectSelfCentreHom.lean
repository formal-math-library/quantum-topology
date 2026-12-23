/-
The 1-morphisms of the centre of 2-vector spaces over the braiding.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectSelfCentreObj

/-!
# 1-morphisms of the centre of 2-vector spaces

With one degree, every natural and monoidal family of cells over a 1-morphism between two
half-braidings by exchange is the family of naturality squares of the exchange.

## Main results

* `HigherFusion.GradedTwoVect.isEquivalence_lift`: the lift of the identity to the centre is an
  equivalence on each category of 1-morphisms.
* `HigherFusion.GradedTwoVect.isLinearDrinfeldCentre_self`: so `2Vect` is its own centre.
-/

universe u v

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {a b : GradedTwoVect k G} {f : a ⟶ b}

/-- The entry, at the summand `i` of `x`, from `p` to `q` of a cell over `f` at `x`. -/
def cellEntry (γ : CellOver (tensorAssociator k G) (swapHalfBraiding a).app
    (swapHalfBraiding b).app f) (x : GradedTwoVect k G) (i : x.ι) (p q : f.basis) : k :=
  (γ x).hom.mat (Meet.mk (p, i) (f.tgt p, i) rfl) (Meet.mk (f.src q, i) (i, q) rfl)

omit [CommGroup G] in
/-- A relabelling after an isomorphism moves its column. -/
theorem trans_relabel_mat {X Y : GradedTwoVect k G} {u v w : X ⟶ Y} {φ : u ≅ v} {ψ : v ≅ w}
    {e : v.basis ≃ w.basis} {hs ht} (hψ : ψ.hom = monoHom e (fun _ => 1) hs ht) {r : u.basis}
    {c : w.basis} : (φ ≪≫ ψ).hom.mat r c = φ.hom.mat r (e.symm c) := by
  rw [Iso.trans_hom, hψ, comp_monoHom_mat, mul_one]

variable [Subsingleton G]
  {γ : CellOver (tensorAssociator k G) (swapHalfBraiding a).app (swapHalfBraiding b).app f}

/-- By naturality the entries are those at the unit. -/
theorem cellEntry_eq_unit
    (hn : CellNatural (swapHalfBraiding a).squares (swapHalfBraiding b).squares γ)
    (x : GradedTwoVect k G) (i : x.ι) (p q : f.basis) :
    cellEntry γ x i p q = cellEntry γ (unitObj k G) () p q := by
  by_cases hpq : f.src p = f.src q ∧ f.tgt p = f.tgt q
  swap
  · have hz : ∀ (y : GradedTwoVect k G) (j : y.ι), cellEntry γ y j p q = 0 := fun y j =>
      (γ y).hom.mat_eq_zero _ _ fun e => hpq ⟨congrArg Prod.fst e.1, congrArg Prod.snd e.2⟩
    rw [hz, hz]
  let g : unitObj k G ⟶ x := ⟨Unit, id, fun _ => i, fun _ => Subsingleton.elim _ _⟩
  have h : (tensorAssociator k G).tensorHom (𝟙 a) g ◁ (γ x).hom ≫
      (pasteNat ((swapBraiding k G).bNat (𝟙 a) g)
        ((tensorAssociator k G).tensorInterchange g f)).hom =
      (pasteNat ((tensorAssociator k G).tensorInterchange f g).symm
          ((swapBraiding k G).bNat (𝟙 b) g)).hom ≫
        (γ (unitObj k G)).hom ▷ (tensorAssociator k G).tensorHom g (𝟙 b) := hn g
  simp only [pasteNat, TensorAssociator.tensorInterchange, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom,
    tensorHomIso_inv, tensorator_eq, bNat_eq, monoIso_hom, monoIso_inv, associator_eq,
    leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom,
    monoHom_comp] at h
  have h' := congrArg (fun m => Hom₂.mat m
    (Meet.mk (f.src p, ()) (Meet.mk (p, i) (f.tgt p, i) rfl) rfl)
    (Meet.mk (Meet.mk (f.src q, ()) ((), q) rfl) ((), f.tgt q) rfl)) h
  have h₂ := (comp_monoHom_mat _ _ _ _ _ _ _).symm.trans (h'.trans (monoHom_comp_mat _ _ _ _ _ _ _))
  simp only [Units.val_one, inv_one, one_mul, mul_one] at h₂
  refine Eq.trans ?_ (Eq.trans h₂ ?_)
  · show cellEntry γ x i p q = _
    refine Eq.symm (Eq.trans (whiskerLeft_mat (k := k) _ _ _ _) (Eq.trans (if_pos ?_) ?_))
    · exact Prod.ext hpq.1 rfl
    · rfl
  · refine Eq.trans (whiskerRight_mat (k := k) _ _ _ _) (Eq.trans (if_pos ?_) ?_)
    · exact Prod.ext rfl hpq.2
    · rfl

/-- By monoidality the entries at the unit are idempotent. -/
theorem sum_cellEntry_mul
    (hn : CellNatural (swapHalfBraiding a).squares (swapHalfBraiding b).squares γ)
    (hm : CellMonoidal (swapHalfBraiding a).monoidality (swapHalfBraiding b).monoidality γ)
    (p q : f.basis) :
    ∑ r, cellEntry γ (unitObj k G) () p r * cellEntry γ (unitObj k G) () r q =
      cellEntry γ (unitObj k G) () p q := by
  have h : (tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom f (𝟙 (unitObj k G)))
        (𝟙 (unitObj k G)) ◁ ((hexagonators k G).hexR b (unitObj k G) (unitObj k G)).hom ≫
      (pasteNat ((tensorAssociator k G).tensorNat (γ (unitObj k G)) (idNat (𝟙 (unitObj k G))))
        (pasteNat ((tensorAssociator k G).assocNat (𝟙 (unitObj k G)) f (𝟙 (unitObj k G)))
          ((tensorAssociator k G).tensorNat (idNat (𝟙 (unitObj k G))) (γ (unitObj k G))))).hom =
    (pasteNat ((tensorAssociator k G).assocNat f (𝟙 (unitObj k G)) (𝟙 (unitObj k G)))
        (pasteNat (cellAtTensor γ (unitObj k G) (unitObj k G))
          ((tensorAssociator k G).assocNat (𝟙 (unitObj k G)) (𝟙 (unitObj k G)) f))).hom ≫
      ((hexagonators k G).hexR a (unitObj k G) (unitObj k G)).hom ▷
        (tensorAssociator k G).tensorHom (𝟙 (unitObj k G))
          ((tensorAssociator k G).tensorHom (𝟙 (unitObj k G)) f) :=
    hm (unitObj k G) (unitObj k G)
  have hh : (hexagonators k G).hexR = fun A B C =>
      relabel (hexREquiv A B C) (hexREquiv_src A B C) (hexREquiv_tgt A B C) := rfl
  have h' := congrArg (fun m => Hom₂.mat m
    (Meet.mk ((p, ()), ()) (Meet.mk ((f.tgt p, ()), ()) (Meet.mk (f.tgt p, ((), ()))
      (((), ()), f.tgt p) rfl) rfl) rfl)
    (Meet.mk (Meet.mk ((f.src q, ()), ()) (Meet.mk (((), f.src q), ()) ((), (f.src q, ())) rfl) rfl)
      ((), ((), q)) rfl)) h
  dsimp only [swapHalfBraiding_app] at h'
  simp only [hh, cellAtTensor, pasteNat, TensorAssociator.tensorNat, idNat, swapHalfBraiding_app,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, id_eq_monoHom, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorHomIso_hom, tensorIdIso_eq, tensorator_eq, assocNat_eq, monoIso_hom,
    monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom,
    monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp, Units.val_one, inv_one, mul_one] at h'
  simp only [monoHom_comp, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_monoHom, monoHom_whiskerRight, mul_one] at h'
  iterate 3 erw [monoHom_comp_mat] at h'
  erw [comp_mat] at h'
  have hz : ∀ u w : f.basis, ¬(f.src u = f.src w ∧ f.tgt u = f.tgt w) →
      cellEntry γ (unitObj k G) () u w = 0 := fun u w huw =>
    (γ (unitObj k G)).hom.mat_eq_zero _ _ fun e =>
      huw ⟨congrArg Prod.fst e.1, congrArg Prod.snd e.2⟩
  have hθ : ∀ u v, (ρ_ (𝟙 (unitObj k G)) ≪≫ (λ_ (𝟙 (unitObj k G))).symm).hom.mat u v = 1 := by
    intro u v
    simp only [rightUnitor_eq, leftUnitor_eq, Iso.trans_hom, Iso.symm_hom, monoIso_hom,
      monoIso_inv, Units.val_one, inv_one, monoHom_comp, one_mul]
    exact if_pos (Meet.ext (Subsingleton.elim (α := Unit) _ _) (Subsingleton.elim (α := Unit) _ _))
  let C : f.basis → (((tensorAssociator k G).tensorHom
      ((swapBraiding k G).bApp a (unitObj k G) ≫
        (tensorAssociator k G).tensorHom (𝟙 (unitObj k G)) f)
      (𝟙 (unitObj k G) ≫ 𝟙 (unitObj k G))) ≫
      ((tensorAssociator k G).assocApp (unitObj k G) b (unitObj k G) ≫
        (tensorAssociator k G).tensorHom (𝟙 (unitObj k G))
          ((swapBraiding k G).bApp b (unitObj k G)))).basis := fun r =>
    Meet.mk (Meet.mk (f.src r, ()) ((), r) rfl, Meet.mk () () rfl)
      (Meet.mk (((), f.tgt r), ()) ((), (f.tgt r, ())) rfl) rfl
  have hC : Function.Bijective C := by
    refine ⟨fun r r' e => congrArg (fun c => c.fst.1.snd.2) e, fun c => ?_⟩
    refine ⟨c.fst.1.snd.2, Meet.ext (Prod.ext (Meet.ext ?_ rfl) (Meet.ext rfl rfl))
      (Meet.ext ?_ ?_)⟩
    · exact Prod.ext (congrArg Prod.snd c.fst.1.meet).symm rfl
    · exact c.meet
    · exact (congrArg (Equiv.prodAssoc _ _ _) c.meet).trans c.snd.meet
  erw [← Fintype.sum_bijective C hC _ _ (fun r => rfl)] at h'
  erw [Finset.sum_congr rfl (g := fun r => cellEntry γ (unitObj k G) () p r *
    cellEntry γ (unitObj k G) () r q) fun r _ => ?_] at h'
  · rw [one_mul, one_mul, one_mul] at h'
    refine h'.trans ?_
    iterate 5 erw [monoHom_comp_mat]
    erw [comp_monoHom_mat, whiskerLeft_mat, whiskerRight_mat]
    simp only [one_mul, mul_one]
    refine (congrArg (fun t => ite _ (ite _ t 0) 0) (trans_relabel_mat (hψ := by
      simp only [whiskerLeftIso_hom, tensorHomIso_hom, Iso.symm_hom, Iso.refl_hom, monoIso_inv,
        Units.val_one, inv_one, id_eq_monoHom, tensor₂_monoHom, whiskerLeft_monoHom, mul_one]
      rfl))).trans ?_
    by_cases hpq : f.src p = f.src q ∧ f.tgt p = f.tgt q
    swap
    · rw [hz p q hpq]
      refine ite_eq_right_iff.2 fun _ => ite_eq_right_iff.2 fun _ => ?_
      exact (γ _).hom.mat_eq_zero _ _ fun e =>
        hpq ⟨congrArg Prod.fst e.1, congrArg Prod.snd e.2⟩
    refine Eq.trans (if_pos ?_) (Eq.trans (if_pos ?_) ?_)
    · exact Prod.ext (Prod.ext hpq.1 rfl) rfl
    · exact Prod.ext (Subsingleton.elim (α := Unit × Unit) _ _) hpq.2
    exact cellEntry_eq_unit hn ((tensorAssociator k G).tensorObj (unitObj k G) (unitObj k G))
      ((), ()) p q
  · iterate 6 erw [monoHom_comp_mat]
    erw [comp_monoHom_mat, whiskerRight_mat, whiskerLeft_mat, whiskerLeft_mat]
    simp only [one_mul, mul_one]
    by_cases hpr : f.src p = f.src r ∧ f.tgt p = f.tgt r
    swap
    · rw [hz p r hpr, zero_mul]
      refine mul_eq_zero_of_left (ite_eq_right_iff.2 fun _ => ?_) _
      exact mul_eq_zero_of_left (hz p r hpr) _
    by_cases hrq : f.src r = f.src q ∧ f.tgt r = f.tgt q
    swap
    · rw [hz r q hrq, mul_zero]
      refine mul_eq_zero_of_right _ (ite_eq_right_iff.2 fun _ => ite_eq_right_iff.2 fun _ => ?_)
      exact mul_eq_zero_of_right _ (hz r q hrq)
    refine congrArg₂ (· * ·) (Eq.trans (if_pos ?_) ?_)
      (Eq.trans (if_pos ?_) (Eq.trans (if_pos ?_) ?_))
    · refine Meet.ext ?_ ?_
      · exact Prod.ext (Prod.ext rfl hpr.2) rfl
      · exact Prod.ext rfl (Prod.ext hpr.2 rfl)
    · exact (congrArg (cellEntry γ (unitObj k G) () p r * ·) (hθ _ _)).trans (mul_one _)
    · exact Prod.ext (Prod.ext hrq.1 rfl) rfl
    · exact Prod.ext (Prod.ext rfl hrq.1) rfl
    · exact (congrArg (· * cellEntry γ (unitObj k G) () r q) (hθ _ _)).trans (one_mul _)

/-- A natural and monoidal family of cells over `f` has the identity entries. -/
theorem cellEntry_eq_one
    (hn : CellNatural (swapHalfBraiding a).squares (swapHalfBraiding b).squares γ)
    (hm : CellMonoidal (swapHalfBraiding a).monoidality (swapHalfBraiding b).monoidality γ)
    (x : GradedTwoVect k G) (i : x.ι) (p q : f.basis) :
    cellEntry γ x i p q = if p = q then 1 else 0 := by
  rw [cellEntry_eq_unit hn]
  let u := unitObj k G
  let P : f.basis → ((tensorAssociator k G).tensorHom f (𝟙 u) ≫
      (swapBraiding k G).bApp b u).basis := fun r => Meet.mk (r, ()) (f.tgt r, ()) rfl
  let Q : f.basis → ((swapBraiding k G).bApp a u ≫
      (tensorAssociator k G).tensorHom (𝟙 u) f).basis := fun r =>
    Meet.mk (f.src r, ()) ((), r) rfl
  have hQ : Function.Bijective Q :=
    ⟨fun r r' e => congrArg (fun c => c.snd.2) e, fun c => ⟨c.snd.2,
      Meet.ext (Prod.ext (congrArg Prod.snd c.meet).symm rfl) rfl⟩⟩
  have hP : Function.Injective P := fun r r' e => congrArg (fun c => c.fst.1) e
  let N : Matrix f.basis f.basis k := fun r r' => cellEntry γ u () r r'
  let M : Matrix f.basis f.basis k := fun r r' => (γ u).inv.mat (Q r) (P r')
  have hNM : N * M = 1 := by
    ext r r'
    have h := congrArg (fun m => Hom₂.mat m (P r) (P r')) (γ u).hom_inv_id
    erw [comp_mat, ← Fintype.sum_bijective Q hQ _ _ (fun t => rfl), id_mat] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine h.trans ?_
    by_cases e : r = r'
    · rw [if_pos e]
      exact if_pos (congrArg P e)
    · rw [if_neg e]
      exact if_neg fun e' => e (hP e')
  have hNN : N * N = N :=
    Matrix.ext fun r r' => (Matrix.mul_apply).trans (sum_cellEntry_mul hn hm r r')
  have h1 : N = 1 := by
    calc N = N * (N * M) := by rw [hNM, Matrix.mul_one]
      _ = N * M := by rw [← Matrix.mul_assoc, hNN]
      _ = 1 := hNM
  exact (congrFun (congrFun h1 p) q).trans Matrix.one_apply

/-- A natural and monoidal family of cells over `f` is the family of squares of the exchange. -/
theorem cell_eq_swapCell
    (hn : CellNatural (swapHalfBraiding a).squares (swapHalfBraiding b).squares γ)
    (hm : CellMonoidal (swapHalfBraiding a).monoidality (swapHalfBraiding b).monoidality γ)
    (x : GradedTwoVect k G) : γ x = swapCell f x := by
  refine Iso.ext (hom₂_ext fun u v => ?_)
  have hcell : (swapCell f x).hom = monoHom (bNatEquiv f (𝟙 x)) (fun _ => ((1 : kˣ) : k))
      (bNatEquiv_src f (𝟙 x)) (bNatEquiv_tgt f (𝟙 x)) := rfl
  obtain ⟨⟨⟨p, i⟩, z⟩, hu⟩ := u
  obtain ⟨⟨w, ⟨j, q⟩⟩, hv⟩ := v
  obtain rfl : (f.tgt p, i) = z := hu
  have hu : (f.tgt p, i) = (f.tgt p, i) := rfl
  obtain rfl : w = (f.src q, j) := by
    obtain ⟨w₁, w₂⟩ := w
    exact Prod.ext (congrArg Prod.snd hv) (congrArg Prod.fst hv)
  by_cases hij : i = j
  · subst hij
    refine (cellEntry_eq_one hn hm x i p q).trans ?_
    rw [hcell]
    by_cases e : p = q
    · subst e
      rw [if_pos rfl]
      exact ((if_pos rfl).trans Units.val_one).symm
    · rw [if_neg e]
      exact (if_neg fun e' => e (congrArg (fun c => c.snd.2) e')).symm
  · have h0 : ∀ m : (tensorAssociator k G).tensorHom f (𝟙 x) ≫ (swapBraiding k G).bApp b x ⟶
        (swapBraiding k G).bApp a x ≫ (tensorAssociator k G).tensorHom (𝟙 x) f,
        m.mat (Meet.mk (p, i) (f.tgt p, i) hu) (Meet.mk (f.src q, j) (j, q) hv) = 0 :=
      fun m => m.mat_eq_zero _ _ fun e => hij (congrArg Prod.snd e.1)
    exact (h0 _).trans (h0 _).symm

variable (a b) in
/-- The lift of the identity to the centre is an equivalence on each category of 1-morphisms. -/
theorem isEquivalence_lift : ((swapCentral k G).lift a b).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} e => congrArg Subtype.val e⟩
  full := ⟨fun {_ _} η => ⟨η.1, Subtype.ext rfl⟩⟩
  essSurj := ⟨fun X => by
    obtain ⟨f, γ, hn, hm⟩ := X
    obtain rfl : γ = swapCell f := funext (cell_eq_swapCell hn hm)
    exact ⟨f, ⟨Iso.refl _⟩⟩⟩

variable (k G) in
/-- With one degree, 2-vector spaces are their own Drinfeld centre. -/
theorem isLinearDrinfeldCentre_self :
    IsLinearDrinfeldCentre (braided k G) k (untwisted k G) :=
  ⟨monoidal_isLinear _ _, monoidal_isLinear _ _, swapCentral k G,
    ⟨fun _ h => exists_equivalence_swap h, fun b b' => isEquivalence_lift b b'⟩,
    ⟨fun _ _ => { map_add := rfl }, fun _ _ => { map_smul := fun _ _ => rfl }⟩⟩

end HigherFusion.GradedTwoVect

end
