import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Triangle

/-!
# Maps out of universal apexes

A morphism of degree `0` out of a universal apex is determined by its composites with the legs.
If an edge and a natural family of simplices two dimensions higher relate two cocones, then the
map of the second is the map of the first followed by the edge, up to a boundary.

## Main definitions and results

* `InfinityCat.DGNerve.TopCocone.restrict`: a cocone restricted along a map of shapes.
* `InfinityCat.DGNerve.TopCocone.IsUniversal.eq_of_heq_leg`: uniqueness.
* `InfinityCat.DGNerve.TopCocone.IsUniversal.exists_d_eq_comp_sub`: the homotopy.
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory Simplex

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

namespace TopCocone

variable {K L : SSet.{max u v}} {q : K ⟶ dgNerve k C} {T V W : C}

/-- A cocone restricted along a map of shapes. -/
def restrict (c : TopCocone q T) (ι : L ⟶ K) : TopCocone (ι ≫ q) T where
  simplex κ := c.simplex (ι.app _ κ)
  last κ := c.last (ι.app _ κ)
  map_castSucc κ := c.map_castSucc (ι.app _ κ)
  map_extendLast f κ :=
    (c.map_extendLast f (ι.app _ κ)).trans
      (congrArg c.simplex (NatTrans.naturality_apply ι _ κ).symm)

variable {P : Set C} {c : TopCocone q T}

/-- Morphisms out of a universal apex with the same composites with the legs are equal. -/
theorem IsUniversal.eq_of_heq_leg (hc : c.IsUniversal P) (hV : V ∈ P)
    {φ φ' : (hom (k := k) T V).X 0}
    (h : ∀ (a : ℕ) (κ : K _⦋a⦌),
      comp (k := k) 0 a a (zero_add _) φ (c.leg κ) =
        comp (k := k) 0 a a (zero_add _) φ' (c.leg κ)) : φ = φ' := by
  refine sub_eq_zero.1 (hc.eq_zero hV 0 _ fun a κ n hn => ?_)
  obtain rfl : n = (a : ℤ) := by omega
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact h a κ

/-- **Two cocones related over an edge give homotopic maps out of a universal apex.** -/
theorem IsUniversal.exists_d_eq_comp_sub (hc : c.IsUniversal P) (c' : TopCocone q V)
    (c'' : TopCocone q W) (hV : V ∈ P) (hW : W ∈ P) (e : Simplex k C 1) (he₀ : e.obj 0 = V)
    (he₁ : e.obj 1 = W) (z : ∀ a, K _⦋a⦌ → Simplex k C (a + 1 + 1))
    (hl : ∀ a κ, (z a κ).map (joinLeft a 1) = q.app (op ⦋a⦌) κ)
    (hr : ∀ a κ, (z a κ).map (joinRight a 1) = e)
    (hnat : ∀ {a b : ℕ} (f : Fin (b + 1) →o Fin (a + 1)) (κ : K _⦋a⦌),
      z b (K.map (X := op ⦋a⦌) (Y := op ⦋b⦌) (SimplexCategory.mkHom f).op κ) =
        (z a κ).map (joinHom f OrderHom.id))
    (h₁ : ∀ a κ, (z a κ).map
      (joinHom OrderHom.id ((OrderHom.const (Fin (0 + 1)) (0 : Fin (1 + 1))))) = c'.simplex κ)
    (h₂ : ∀ a κ, (z a κ).map
      (joinHom OrderHom.id ((OrderHom.const (Fin (0 + 1)) (1 : Fin (1 + 1))))) = c''.simplex κ)
    {φ : (hom (k := k) T V).X 0}
    (hφ : ∀ (a : ℕ) (κ : K _⦋a⦌),
      HEq (comp (k := k) 0 a a (zero_add _) φ (c.leg κ)) (c'.leg κ))
    {φ' : (hom (k := k) T W).X 0}
    (hφ' : ∀ (a : ℕ) (κ : K _⦋a⦌),
      HEq (comp (k := k) 0 a a (zero_add _) φ' (c.leg κ)) (c''.leg κ)) :
    ∃ H : (hom (k := k) T W).X 1, ((hom (k := k) T W).d 1 0).hom H =
      comp (k := k) 0 0 0 (add_zero _) (e.valueAt 0 he₀ he₁ Fin.elim0) φ - φ' := by
  obtain ⟨y, hy, hye, hyz⟩ := hc.exists_tail (n := 1) e
    (fun j => by
      match j with
      | 0 => rwa [he₀]
      | 1 => rwa [he₁])
    z hl hr hnat
  have hy₁ : y.obj 1 = V := (congrFun (congrArg Simplex.obj hye) 0).trans he₀
  have hy₂ : y.obj 2 = W := (congrFun (congrArg Simplex.obj hye) 1).trans he₁
  obtain ⟨φ₀, ψ₀, χ₀, H, hφ₀, hψ₀, hχ₀, hH, rfl⟩ := exists_eq_triangle y hy hy₁ hy₂
  refine ⟨H, hH.trans ?_⟩
  have hch : ∀ j : Fin (1 + 1),
      IsStrictChain (0 : Fin (1 + 1 + 1)) j.succ (Fin.succ ∘ Fin.elim0) := fun j =>
    ⟨Fin.succ_pos _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
  have hval : ∀ (j : Fin (1 + 1)) {U : C} (x : (hom (k := k) T U).X 0)
      (hU : (triangle φ₀ ψ₀ χ₀ H hφ₀ hψ₀ hχ₀ hH).obj j.succ = U)
      (_ : HEq x ((triangle φ₀ ψ₀ χ₀ H hφ₀ hψ₀ hχ₀ hH).rawValue 0 0 j.succ
        (Fin.succ ∘ Fin.elim0)))
      (cU : TopCocone q U) (_ : ∀ a κ, (z a κ).map
        (joinHom OrderHom.id ((OrderHom.const (Fin (0 + 1)) j))) = cU.simplex κ) (a : ℕ)
      (κ : K _⦋a⦌), HEq (comp (k := k) 0 a a (zero_add _) x (c.leg κ)) (cU.leg κ) := by
    intro j U x hU hx cU hcU a κ
    have hi : (z a κ).obj (joinLeft a 1 0) = (c.simplex κ).obj 0 := obj_joinLeft (hl a κ) 0
    have hj : (z a κ).obj (joinRight a 1 j) = U :=
      (congrFun (congrArg Simplex.obj (hr a κ)) j).trans
        ((congrFun (congrArg Simplex.obj hye) j).symm.trans hU)
    have key := valueAt_of_isThrough (hyz a κ) rfl j Fin.elim0 (hch j) hU hi hj
    refine (comp_heq rfl rfl rfl rfl rfl _ (by simp) (hx.trans (valueAt_heq _ rfl hU _).symm)
      HEq.rfl).trans ((heq_of_eq key.symm).trans ((valueAt_heq _ _ _ _).trans
        (HEq.trans ?_ (valueAt_heq _ rfl (cU.last κ) _).symm)))
    refine HEq.trans ?_ ((heq_of_eq (rawValue_map _
      (joinHom OrderHom.id (OrderHom.const (Fin (0 + 1)) j)) (isChain_midChain a)).symm).trans
        (rawValue_heq (hcU a κ) rfl rfl rfl fun _ => rfl))
    refine rawValue_heq rfl (zero_add a) ?_ ?_ fun t => ?_
    · exact (joinHom_joinLeft OrderHom.id (OrderHom.const (Fin (0 + 1)) j) (0 : Fin (a + 1))).symm
    · exact (joinHom_joinRight (OrderHom.id (α := Fin (a + 1)))
        (OrderHom.const (Fin (0 + 1)) j) 0).symm.trans
          (congrArg (joinHom OrderHom.id (OrderHom.const (Fin (0 + 1)) j)) (Fin.ext rfl))
    · show (if h : (t : ℕ) < a then joinLeft a 1 ⟨t + 1, by omega⟩ else _) = _
      rw [dif_pos (show (t : ℕ) < a from t.isLt.trans_eq (zero_add a))]
      exact (joinHom_joinLeft OrderHom.id (OrderHom.const (Fin (0 + 1)) j)
        (⟨t + 1, by omega⟩ : Fin (a + 1))).symm.trans
          (congrArg (joinHom OrderHom.id (OrderHom.const (Fin (0 + 1)) j)) (Fin.ext rfl))
  have h01 : IsChain (0 : Fin 3) 1 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h12 : IsChain (1 : Fin 3) 2 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h02 : IsChain (0 : Fin 3) 2 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have e₀ : φ₀ = φ := hc.eq_of_heq_leg hV fun a κ => eq_of_heq
    ((hval 0 φ₀ rfl ((heq_of_eq (rawValue_eq (triangle φ₀ ψ₀ χ₀ H hφ₀ hψ₀ hχ₀ hH) h01)).symm.trans
      (rawValue_heq rfl rfl rfl rfl fun t => t.elim0)) c' h₁ a κ).trans (hφ a κ).symm)
  have e₂ : χ₀ = φ' := hc.eq_of_heq_leg hW fun a κ => eq_of_heq
    ((hval 1 χ₀ rfl ((heq_of_eq (rawValue_eq (triangle φ₀ ψ₀ χ₀ H hφ₀ hψ₀ hχ₀ hH) h02)).symm.trans
      (rawValue_heq rfl rfl rfl rfl fun t => t.elim0)) c'' h₂ a κ).trans (hφ' a κ).symm)
  have e₁ : ψ₀ = e.valueAt 0 he₀ he₁ Fin.elim0 := eq_of_heq
    ((heq_of_eq (rawValue_eq (triangle φ₀ ψ₀ χ₀ H hφ₀ hψ₀ hχ₀ hH) h12)).symm.trans
      (HEq.trans (HEq.trans (rawValue_heq rfl rfl (i' := (0 : Fin 2).succ) (j' := (1 : Fin 2).succ)
          rfl rfl fun t => t.elim0)
        ((heq_of_eq (rawValue_map (triangle φ₀ ψ₀ χ₀ H hφ₀ hψ₀ hχ₀ hH) (Fin.succOrderEmb 2).toOrderHom
          (i := (0 : Fin 2)) (j := 1) (c := Fin.elim0)
          ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩)).symm.trans
          (rawValue_heq hye rfl rfl rfl fun t => t.elim0)))
        (valueAt_heq e he₀ he₁ _).symm))
  rw [e₀, e₁, e₂]

end TopCocone

end InfinityCat.DGNerve
