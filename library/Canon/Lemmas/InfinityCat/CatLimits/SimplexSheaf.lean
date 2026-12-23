import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.Order.Zorn

/-!
# Functors of simplicial sets glued from their values on simplices

A contravariant functor of simplicial sets is a sheaf on simplices if an element over `L` is the
same as a family of elements over the simplices of `L` that is compatible with the maps between
them.  For such a functor an element over a simplicial subset extends to the whole of a simplicial
set as soon as the elements over the boundaries of the remaining non-degenerate simplices extend:
this is the induction on cells.

## Main definitions and results

* `SSet.IsSheafOnSimplices`.
* `SSet.IsSheafOnSimplices.hom_ext`: elements are determined by their values on simplices.
* `SSet.IsSheafOnSimplices.exists_lift`, `SSet.IsSheafOnSimplices.exists_extension`: induction on
  cells, relative to a map of sheaves and absolute.
-/

universe w w' u

open CategoryTheory Simplicial Opposite

namespace SSet

/-- A contravariant functor of simplicial sets is a *sheaf on simplices* if every compatible
family of elements over the simplices of a simplicial set comes from a unique element over it. -/
def IsSheafOnSimplices (Φ : SSet.{u}ᵒᵖ ⥤ Type w) : Prop :=
  ∀ (L : SSet.{u}) (x : ∀ n : ℕ, (Δ[n] ⟶ L) → Φ.obj (op Δ[n])),
    (∀ (m n : ℕ) (θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (s : Δ[n] ⟶ L),
      Φ.map θ.op (x n s) = x m (θ ≫ s)) →
    ∃! a : Φ.obj (op L), ∀ (n : ℕ) (s : Δ[n] ⟶ L), Φ.map s.op a = x n s

/-- A simplex of a simplicial subset, as a map from a standard simplex to the simplicial set. -/
theorem yonedaEquiv_symm_comp_ι {L : SSet.{u}} (D : L.Subcomplex) {m : ℕ}
    (y : (D : SSet.{u}) _⦋m⦌) : yonedaEquiv.symm y ≫ D.ι = yonedaEquiv.symm y.1 :=
  yonedaEquiv_symm_comp y D.ι

/-- Maps into a fixed simplicial set are a sheaf on simplices. -/
theorem isSheafOnSimplices_yoneda (X : SSet.{u}) : IsSheafOnSimplices (yoneda.obj X) := by
  intro L x hx
  refine ⟨{ app := fun m => ↾fun y => yonedaEquiv (x m.unop.len (yonedaEquiv.symm y))
            naturality := fun m m' g => ?_ }, fun n t => ?_, fun a ha => ?_⟩
  · ext y
    change yonedaEquiv (x _ (yonedaEquiv.symm (L.map g y))) =
      X.map g (yonedaEquiv (x _ (yonedaEquiv.symm y)))
    refine Eq.trans ?_ (yonedaEquiv_naturality g.unop (x _ (yonedaEquiv.symm y))).symm
    refine congrArg yonedaEquiv ?_
    exact (congrArg (x m'.unop.len) (yonedaEquiv_symm_naturality_left g.unop y).symm).trans
      (hx _ _ (stdSimplex.map g.unop) (yonedaEquiv.symm y)).symm
  · refine yonedaEquiv.injective ?_
    exact (yonedaEquiv_comp _ _).trans (congrArg (fun φ => yonedaEquiv (x n φ))
      (yonedaEquiv.symm_apply_apply t))
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y => ?_
    obtain ⟨m⟩ := m
    induction m using SimplexCategory.rec with | _ k =>
    have h := congrArg yonedaEquiv (ha k (yonedaEquiv.symm y))
    exact ((congrArg (a.app _) (yonedaEquiv.apply_symm_apply y)).symm.trans
      (yonedaEquiv_comp _ _).symm).trans h

namespace IsSheafOnSimplices

variable {Φ : SSet.{u}ᵒᵖ ⥤ Type w} (hΦ : IsSheafOnSimplices Φ)

include hΦ

/-- Elements with the same values on all simplices are equal. -/
theorem hom_ext {L : SSet.{u}} {a b : Φ.obj (op L)}
    (h : ∀ (n : ℕ) (s : Δ[n] ⟶ L), Φ.map s.op a = Φ.map s.op b) : a = b :=
  (hΦ L (fun _ s => Φ.map s.op b) fun _ _ θ s => by
    rw [← Functor.map_comp_apply, ← op_comp]).unique h fun _ _ => rfl

/-- An element over a simplicial subset, and one over a non-degenerate simplex outside it that
agree on the boundary of the simplex, come from an element over the union of the two. -/
theorem exists_glue_simplex {L : SSet.{u}} (C : L.Subcomplex) {n : ℕ} {x : L _⦋n⦌}
    (hx : x ∈ L.nonDegenerate n) (hxC : x ∉ C.obj _) (β : (∂Δ[n] : SSet.{u}) ⟶ C)
    (hβ : β ≫ C.ι = ∂Δ[n].ι ≫ yonedaEquiv.symm x) (c : Φ.obj (op (C : SSet.{u})))
    (b : Φ.obj (op Δ[n])) (hb : Φ.map ∂Δ[n].ι.op b = Φ.map β.op c) :
    ∃ c' : Φ.obj (op ((C ⊔ Subcomplex.ofSimplex x : L.Subcomplex) : SSet.{u})),
      Φ.map (Subcomplex.homOfLE (le_sup_left : C ≤ C ⊔ Subcomplex.ofSimplex x)).op c' = c ∧
      Φ.map (yonedaEquiv.symm (⟨x, Or.inr (Subcomplex.mem_ofSimplex_obj x)⟩ :
        ((C ⊔ Subcomplex.ofSimplex x : L.Subcomplex) : SSet.{u}) _⦋n⦌)).op c' = b := by
  classical
  let C' : L.Subcomplex := C ⊔ Subcomplex.ofSimplex x
  let σ : (Δ[n] : SSet.{u}) ⟶ L := yonedaEquiv.symm x
  let R : ∀ m : ℕ, (Δ[m] ⟶ L) → Φ.obj (op Δ[m]) → Prop := fun m s v =>
    (∃ t : Δ[m] ⟶ (C : SSet.{u}), t ≫ C.ι = s ∧ Φ.map t.op c = v) ∨
      ∃ θ : (Δ[m] : SSet.{u}) ⟶ Δ[n], θ ≫ σ = s ∧ Φ.map θ.op b = v
  have hR : ∀ (m : ℕ) (s : Δ[m] ⟶ (C' : SSet.{u})), ∃ v, R m (s ≫ C'.ι) v := by
    intro m s
    obtain ⟨y, rfl⟩ := yonedaEquiv.symm.surjective s
    rcases y.2 with hy | hy
    · exact ⟨_, Or.inl ⟨yonedaEquiv.symm ⟨y.1, hy⟩, (yonedaEquiv_symm_comp_ι C _).trans
        (yonedaEquiv_symm_comp_ι C' y).symm, rfl⟩⟩
    · obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff x _).1 hy
      exact ⟨_, Or.inr ⟨stdSimplex.map φ, (yonedaEquiv_symm_naturality_left φ x).trans
        ((congrArg yonedaEquiv.symm hφ).trans (yonedaEquiv_symm_comp_ι C' y).symm), rfl⟩⟩
  have hbd : ∀ {m : ℕ} (θ : (Δ[m] : SSet.{u}) ⟶ Δ[n])
      (h : yonedaEquiv θ ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj _),
      yonedaEquiv.symm (⟨_, h⟩ : (∂Δ[n] : SSet.{u}) _⦋m⦌) ≫ ∂Δ[n].ι = θ := fun θ h =>
    (yonedaEquiv_symm_comp_ι _ _).trans (yonedaEquiv.symm_apply_apply θ)
  have key : ∀ {m : ℕ} (θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) {s : Δ[m] ⟶ L}, θ ≫ σ = s →
      (∀ t : Δ[m] ⟶ (C : SSet.{u}), t ≫ C.ι ≠ s) →
        Epi (stdSimplex.objEquiv (yonedaEquiv θ)) := by
    intro m θ s hs hC
    rw [SimplexCategory.epi_iff_surjective]
    by_contra hsurj
    have hθ : yonedaEquiv θ ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj _ := hsurj
    refine hC (yonedaEquiv.symm (⟨_, hθ⟩ : (∂Δ[n] : SSet.{u}) _⦋m⦌) ≫ β) ?_
    rw [Category.assoc, hβ, ← Category.assoc]
    exact (congrArg (· ≫ σ) (hbd θ hθ)).trans hs
  have hfactor : ∀ {m : ℕ} (θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) {s : Δ[m] ⟶ L}, θ ≫ σ = s →
      ∀ t : Δ[m] ⟶ (C : SSet.{u}), t ≫ C.ι = s → Φ.map θ.op b = Φ.map t.op c := by
    intro m θ s hs t ht
    have hθ : yonedaEquiv θ ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj _ := by
      intro hsurj
      have hepi : Epi (stdSimplex.objEquiv (yonedaEquiv θ)) :=
        SimplexCategory.epi_iff_surjective.2 hsurj
      obtain ⟨⟨hθ⟩⟩ := isSplitEpi_of_epi (stdSimplex.objEquiv (yonedaEquiv θ))
      refine hxC ?_
      have h₁ : stdSimplex.map hθ.section_ ≫ θ = 𝟙 _ := by
        have h₂ : stdSimplex.map (stdSimplex.objEquiv (yonedaEquiv θ)) = θ :=
          yonedaEquiv.injective ((yonedaEquiv_map _).trans (stdSimplex.objEquiv.symm_apply_apply _))
        exact (congrArg (stdSimplex.map hθ.section_ ≫ ·) h₂.symm).trans
          ((stdSimplex.map_comp _ _).symm.trans ((congrArg stdSimplex.map hθ.id).trans
            (stdSimplex.map_id _)))
      have h₃ : σ = (stdSimplex.map hθ.section_ ≫ t) ≫ C.ι := by
        rw [Category.assoc, ht, ← hs, ← Category.assoc, h₁, Category.id_comp]
      have h₄ := congrArg yonedaEquiv h₃
      rw [Equiv.apply_symm_apply, yonedaEquiv_comp] at h₄
      rw [h₄]
      exact (yonedaEquiv (stdSimplex.map hθ.section_ ≫ t)).2
    have ht' : t = yonedaEquiv.symm (⟨_, hθ⟩ : (∂Δ[n] : SSet.{u}) _⦋m⦌) ≫ β := by
      rw [← cancel_mono C.ι, ht, Category.assoc, hβ, ← Category.assoc]
      exact ((congrArg (· ≫ σ) (hbd θ hθ)).trans hs).symm
    rw [ht', op_comp, Functor.map_comp_apply, ← hb, ← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun φ => Φ.map (Quiver.Hom.op φ) b) (hbd θ hθ).symm
  have hunique : ∀ (m : ℕ) (s : Δ[m] ⟶ L) v v', R m s v → R m s v' → v = v' := by
    rintro m s _ _ (⟨t, ht, rfl⟩ | ⟨θ, hθ, rfl⟩) (⟨t', ht', rfl⟩ | ⟨θ', hθ', rfl⟩)
    · rw [(cancel_mono C.ι).1 (ht.trans ht'.symm)]
    · exact (hfactor θ' hθ' t ht).symm
    · exact hfactor θ hθ t' ht'
    · by_cases hs : ∃ t : Δ[m] ⟶ (C : SSet.{u}), t ≫ C.ι = s
      · obtain ⟨t, ht⟩ := hs
        rw [hfactor θ hθ t ht, hfactor θ' hθ' t ht]
      · push Not at hs
        have := key θ hθ hs
        have h : ∀ φ : (Δ[m] : SSet.{u}) ⟶ Δ[n], φ ≫ σ = s →
            yonedaEquiv s = L.map (stdSimplex.objEquiv (yonedaEquiv φ)).op x := fun φ hφ => by
          rw [← hφ, yonedaEquiv_comp]
          exact yonedaEquiv_symm_app_objEquiv_symm x (stdSimplex.objEquiv (yonedaEquiv φ))
        rw [yonedaEquiv.injective (stdSimplex.objEquiv.injective (L.unique_nonDegenerate_map
          (yonedaEquiv s) _ ⟨x, hx⟩ (h θ hθ) _ ⟨x, hx⟩ (h θ' hθ')))]
  choose v hv using hR
  obtain ⟨c', hc', -⟩ := hΦ _ v fun m k θ s => by
    refine hunique m ((θ ≫ s) ≫ C'.ι) _ _ ?_ (hv m _)
    rcases hv k s with ⟨t, ht, hv'⟩ | ⟨φ, hφ, hv'⟩
    · exact Or.inl ⟨θ ≫ t, by rw [Category.assoc, ht, Category.assoc],
        by rw [op_comp, Functor.map_comp_apply, hv']⟩
    · exact Or.inr ⟨θ ≫ φ, by rw [Category.assoc, hφ, Category.assoc],
        by rw [op_comp, Functor.map_comp_apply, hv']⟩
  refine ⟨c', hΦ.hom_ext fun m s => ?_, ?_⟩
  · rw [← Functor.map_comp_apply, ← op_comp, hc']
    refine hunique m _ _ _ (hv m _) (Or.inl ⟨s, ?_, rfl⟩)
    rw [Category.assoc, Subcomplex.homOfLE_ι]
  · rw [hc']
    refine hunique n _ _ _ (hv n _) (Or.inr ⟨𝟙 _, ?_, by rw [op_id, Functor.map_id_apply]⟩)
    exact (Category.id_comp _).trans (yonedaEquiv_symm_comp_ι C'
      (⟨x, Or.inr (Subcomplex.mem_ofSimplex_obj x)⟩ : (C' : SSet.{u}) _⦋n⦌)).symm

/-- Induction on cells, relative to a map of sheaves on simplices: an element over a simplicial
subset, lying over a given one, extends to an element lying over it on the whole simplicial set if
this holds for the boundaries of the non-degenerate simplices outside the subset. -/
theorem exists_lift {Ψ : SSet.{u}ᵒᵖ ⥤ Type w'} (hΨ : IsSheafOnSimplices Ψ) (π : ∀ K, Φ.obj K → Ψ.obj K)
    (hπ : ∀ {K K' : SSet.{u}ᵒᵖ} (f : K ⟶ K') (z : Φ.obj K), π K' (Φ.map f z) = Ψ.map f (π K z))
    {L : SSet.{u}} (ψ : Ψ.obj (op L)) (A : L.Subcomplex) (a : Φ.obj (op (A : SSet.{u})))
    (ha : π _ a = Ψ.map A.ι.op ψ)
    (hfill : ∀ (n : ℕ) (x : L _⦋n⦌), x ∈ L.nonDegenerate n → x ∉ A.obj _ →
      ∀ b : Φ.obj (op (∂Δ[n] : SSet.{u})),
        π _ b = Ψ.map (∂Δ[n].ι ≫ yonedaEquiv.symm x).op ψ →
        ∃ c, Φ.map ∂Δ[n].ι.op c = b ∧ π _ c = Ψ.map (yonedaEquiv.symm x).op ψ) :
    ∃ b : Φ.obj (op L), Φ.map A.ι.op b = a ∧ π _ b = ψ := by
  classical
  let T := Σ C : L.Subcomplex, Φ.obj (op (C : SSet.{u}))
  let le : T → T → Prop := fun p q =>
    ∃ h : p.1 ≤ q.1, Φ.map (Subcomplex.homOfLE h).op q.2 = p.2
  have hrefl : ∀ p, le p p := fun p => ⟨le_rfl, by simp [Subcomplex.homOfLE_refl]⟩
  have htrans : ∀ {p q r}, le p q → le q r → le p r := fun ⟨h, e⟩ ⟨h', e'⟩ => ⟨h.trans h', by
    rw [← e, ← e', ← Functor.map_comp_apply, ← op_comp, Subcomplex.homOfLE_comp]⟩
  let : Preorder T := { le := le, le_refl := hrefl, le_trans := fun _ _ _ => htrans }
  obtain ⟨⟨C, c⟩, hAC, hmax⟩ := zorn_le_nonempty₀ {p : T | le ⟨A, a⟩ p ∧ π _ p.2 = Ψ.map p.1.ι.op ψ} (fun 𝒞 h𝒞 hchain p hp => by
    let U : L.Subcomplex := ⨆ q : 𝒞, q.1.1
    have hU : ∀ (m : ℕ) (s : Δ[m] ⟶ (U : SSet.{u})),
        ∃ (q : 𝒞) (t : Δ[m] ⟶ (q.1.1 : SSet.{u})), t ≫ q.1.1.ι = s ≫ U.ι := by
      intro m s
      obtain ⟨y, rfl⟩ := yonedaEquiv.symm.surjective s
      have := y.2
      simp only [U, Subfunctor.iSup_obj, Set.mem_iUnion] at this
      obtain ⟨q, hq⟩ := this
      exact ⟨q, yonedaEquiv.symm ⟨y.1, hq⟩, (yonedaEquiv_symm_comp_ι q.1.1 _).trans
        (yonedaEquiv_symm_comp_ι U y).symm⟩
    choose q t ht using hU
    have hagree : ∀ {m : ℕ} (q₁ q₂ : 𝒞) (t₁ : Δ[m] ⟶ (q₁.1.1 : SSet.{u}))
        (t₂ : Δ[m] ⟶ (q₂.1.1 : SSet.{u})), t₁ ≫ q₁.1.1.ι = t₂ ≫ q₂.1.1.ι →
          Φ.map t₁.op q₁.1.2 = Φ.map t₂.op q₂.1.2 := by
      intro m q₁ q₂ t₁ t₂ h
      rcases hchain.total q₁.2 q₂.2 with ⟨h', e⟩ | ⟨h', e⟩
      · rw [← e, ← Functor.map_comp_apply, ← op_comp]
        refine congrArg (fun φ => Φ.map (Quiver.Hom.op φ) q₂.1.2) ?_
        rw [← cancel_mono q₂.1.1.ι, Category.assoc, Subcomplex.homOfLE_ι, h]
      · rw [← e, ← Functor.map_comp_apply, ← op_comp]
        refine congrArg (fun φ => Φ.map (Quiver.Hom.op φ) q₁.1.2) ?_
        rw [← cancel_mono q₁.1.1.ι, Category.assoc, Subcomplex.homOfLE_ι, h]
    obtain ⟨d, hd, -⟩ := hΦ _ (fun m s => Φ.map (t m s).op (q m s).1.2) fun m k θ s => by
      rw [← Functor.map_comp_apply, ← op_comp]
      exact hagree _ _ _ _ (by rw [Category.assoc, ht, ht, Category.assoc])
    have hle : ∀ r : 𝒞, le r.1 ⟨U, d⟩ := fun r => ⟨le_iSup (fun q : 𝒞 => q.1.1) r,
      hΦ.hom_ext fun m s => by
        rw [← Functor.map_comp_apply, ← op_comp, hd]
        exact hagree _ _ _ _ (by rw [ht, Category.assoc, Subcomplex.homOfLE_ι])⟩
    have hd' : π _ d = Ψ.map U.ι.op ψ := hΨ.hom_ext fun m s => by
      rw [← hπ, hd, hπ, (h𝒞 (q m s).2).2, ← Functor.map_comp_apply, ← op_comp,
        ← Functor.map_comp_apply, ← op_comp, ht]
    exact ⟨⟨U, d⟩, ⟨htrans (h𝒞 hp).1 (hle ⟨p, hp⟩), hd'⟩, fun r hr => hle ⟨r, hr⟩⟩)
    ⟨A, a⟩ ⟨hrefl _, ha⟩
  obtain ⟨hA, hc⟩ := hAC
  have hcψ : π _ c = Ψ.map C.ι.op ψ := hmax.1.2
  suffices hC : C = ⊤ by
    subst hC
    refine ⟨Φ.map (Subcomplex.topIso L).inv.op c, ?_, ?_⟩
    · rw [← Functor.map_comp_apply, ← op_comp]
      refine (congrArg (fun φ => Φ.map (Quiver.Hom.op φ) c) ?_).trans hc
      rfl
    · rw [hπ, hcψ, ← Functor.map_comp_apply, ← op_comp, Subcomplex.topIso_inv_ι, op_id,
        Functor.map_id_apply]
  by_contra hC
  have hex : ∃ n, ∃ x : L _⦋n⦌, x ∈ L.nonDegenerate n ∧ x ∉ C.obj _ := by
    by_contra h
    push Not at h
    exact hC ((Subcomplex.eq_top_iff_contains_nonDegenerate C).2 fun n x hx => h n x hx)
  let n := Nat.find hex
  obtain ⟨x, hx, hxC⟩ := Nat.find_spec hex
  have hlow : ∀ m < n, ∀ y : L _⦋m⦌, y ∈ C.obj _ := fun m hm y => by
    obtain ⟨k, f, hf, z, rfl⟩ := L.exists_nonDegenerate y
    refine C.map f.op ?_
    by_contra hz
    exact absurd (Nat.find_min' hex ⟨z.1, z.2, hz⟩)
      (not_le.2 (lt_of_le_of_lt (SimplexCategory.len_le_of_epi f) hm))
  have hβ : Subcomplex.range (∂Δ[n].ι ≫ yonedaEquiv.symm x) ≤ C := by
    rw [Subcomplex.le_iff_contains_nonDegenerate]
    intro m y hy
    obtain ⟨z, hz⟩ := hy
    by_cases hm : m < n
    · exact hlow m hm _
    · have hz' : z ∈ (∂Δ[n] : SSet.{u}).degenerate m := by
        rw [degenerate_eq_univ_of_hasDimensionLT (∂Δ[n] : SSet.{u}) n m (by omega)]
        trivial
      exact absurd (hz ▸ degenerate_app_apply hz' _)
        ((mem_nonDegenerate_iff_notMem_degenerate L y.1).1 y.2)
  let β : (∂Δ[n] : SSet.{u}) ⟶ (C : SSet.{u}) := Subcomplex.lift _ hβ
  obtain ⟨b, hb, hbψ⟩ := hfill n x hx (fun h => hxC (hA _ h)) (Φ.map β.op c) (by
    rw [hπ, hcψ, ← Functor.map_comp_apply, ← op_comp, Subcomplex.lift_ι])
  obtain ⟨c', hc', hb'⟩ := hΦ.exists_glue_simplex C hx hxC β (Subcomplex.lift_ι _ _) c b hb
  have hc'ψ : π _ c' = Ψ.map (C ⊔ Subcomplex.ofSimplex x).ι.op ψ := hΨ.hom_ext fun m s => by
    obtain ⟨y, rfl⟩ := yonedaEquiv.symm.surjective s
    rcases y.2 with hy | hy
    · have e : yonedaEquiv.symm y = yonedaEquiv.symm (⟨y.1, hy⟩ : (C : SSet.{u}) _⦋m⦌) ≫
          Subcomplex.homOfLE le_sup_left := by
        rw [← cancel_mono (C ⊔ Subcomplex.ofSimplex x).ι, Category.assoc, Subcomplex.homOfLE_ι]
        exact (yonedaEquiv_symm_comp_ι _ y).trans
          (yonedaEquiv_symm_comp_ι C (⟨y.1, hy⟩ : (C : SSet.{u}) _⦋m⦌)).symm
      rw [e, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ← hπ, hc', hcψ,
        ← Functor.map_comp_apply _ _ (Subcomplex.homOfLE _).op, ← op_comp,
        Subcomplex.homOfLE_ι]
    · obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff x _).1 hy
      have e : stdSimplex.map φ ≫ yonedaEquiv.symm (⟨x, Or.inr (Subcomplex.mem_ofSimplex_obj x)⟩ :
          ((C ⊔ Subcomplex.ofSimplex x : L.Subcomplex) : SSet.{u}) _⦋n⦌) = yonedaEquiv.symm y :=
        (yonedaEquiv_symm_naturality_left φ _).trans (congrArg yonedaEquiv.symm (Subtype.ext hφ))
      let x' : Δ[n] ⟶ ((C ⊔ Subcomplex.ofSimplex x : L.Subcomplex) : SSet.{u}) :=
        yonedaEquiv.symm ⟨x, Or.inr (Subcomplex.mem_ofSimplex_obj x)⟩
      have h : Ψ.map x'.op (π _ c') =
          Ψ.map x'.op (Ψ.map (C ⊔ Subcomplex.ofSimplex x).ι.op ψ) := by
        rw [← hπ, ← Functor.map_comp_apply, ← op_comp]
        refine (congrArg (π _) hb').trans (hbψ.trans ?_)
        exact congrArg (fun ρ => Ψ.map (Quiver.Hom.op ρ) ψ) (yonedaEquiv_symm_comp_ι _
          (⟨x, Or.inr (Subcomplex.mem_ofSimplex_obj x)⟩ :
            ((C ⊔ Subcomplex.ofSimplex x : L.Subcomplex) : SSet.{u}) _⦋n⦌)).symm
      rw [← e, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      exact congrArg (Ψ.map (stdSimplex.map φ).op) h
  obtain ⟨hle', -⟩ := hmax.2 (y := ⟨C ⊔ Subcomplex.ofSimplex x, c'⟩)
    ⟨htrans ⟨hA, hc⟩ ⟨le_sup_left, hc'⟩, hc'ψ⟩ ⟨le_sup_left, hc'⟩
  exact hxC (hle' _ (Or.inr (Subcomplex.mem_ofSimplex_obj x)))

/-- Induction on cells: an element over a simplicial subset extends to the whole simplicial set if
the elements over the boundaries of the non-degenerate simplices outside the subset extend. -/
theorem exists_extension {L : SSet.{u}} (A : L.Subcomplex) (a : Φ.obj (op (A : SSet.{u})))
    (hfill : ∀ (n : ℕ) (x : L _⦋n⦌), x ∈ L.nonDegenerate n → x ∉ A.obj _ →
      ∀ b : Φ.obj (op (∂Δ[n] : SSet.{u})), ∃ c, Φ.map ∂Δ[n].ι.op c = b) :
    ∃ b : Φ.obj (op L), Φ.map A.ι.op b = a :=
  let Ψ : SSet.{u}ᵒᵖ ⥤ Type := (Functor.const _).obj PUnit
  have hΨ : IsSheafOnSimplices Ψ := fun _ _ _ => ⟨⟨⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  let ⟨b, hb, _⟩ := hΦ.exists_lift hΨ (fun _ _ => ⟨⟩) (fun _ _ => rfl) ⟨⟩ A a rfl
    fun n x hx hxA b _ => let ⟨c, hc⟩ := hfill n x hx hxA b; ⟨c, hc, rfl⟩
  ⟨b, hb⟩

/-- Induction on cells for constraints: if a condition on the elements over simplicial sets over
`L` passes to restrictions, can be checked on simplices, and extends from the boundary of every
non-degenerate simplex of `L`, then some element over `L` satisfies it. -/
theorem exists_of_local {L : SSet.{u}}
    (P : ∀ C : SSet.{u}, (C ⟶ L) → Φ.obj (op C) → Prop)
    (hmap : ∀ {C D : SSet.{u}} (f : C ⟶ D) (s : D ⟶ L) (q : Φ.obj (op D)),
      P D s q → P C (f ≫ s) (Φ.map f.op q))
    (hlocal : ∀ (C : SSet.{u}) (s : C ⟶ L) (q : Φ.obj (op C)),
      (∀ (n : ℕ) (t : Δ[n] ⟶ C), P Δ[n] (t ≫ s) (Φ.map t.op q)) → P C s q)
    (hfill : ∀ (n : ℕ) (x : L _⦋n⦌), x ∈ L.nonDegenerate n → ∀ b,
      P (∂Δ[n] : SSet.{u}) (∂Δ[n].ι ≫ yonedaEquiv.symm x) b →
        ∃ c, Φ.map ∂Δ[n].ι.op c = b ∧ P Δ[n] (yonedaEquiv.symm x) c) :
    ∃ q, P L (𝟙 L) q := by
  let Φ' : SSet.{u}ᵒᵖ ⥤ Type max u w :=
    { obj := fun C => {p : (C.unop ⟶ L) × Φ.obj C // P C.unop p.1 p.2}
      map := fun f => ↾fun p => ⟨(f.unop ≫ p.1.1, Φ.map f p.1.2), hmap f.unop _ _ p.2⟩
      map_id := fun C => by
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨s, q⟩, hp⟩
        exact Subtype.ext (Prod.ext (Category.id_comp s) (Functor.map_id_apply Φ C q))
      map_comp := fun f g => by
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨s, q⟩, hp⟩
        exact Subtype.ext (Prod.ext (Category.assoc _ _ s) (Functor.map_comp_apply Φ f g q)) }
  have hY : IsSheafOnSimplices (yoneda.obj L) := isSheafOnSimplices_yoneda L
  have hΦ' : IsSheafOnSimplices Φ' := fun C x hx => by
    obtain ⟨s, hs, hs'⟩ := hY C (fun n t => (x n t).1.1)
      fun m n θ t => congrArg (fun p => p.1.1) (hx m n θ t)
    obtain ⟨q, hq, hq'⟩ := hΦ C (fun n t => (x n t).1.2)
      fun m n θ t => congrArg (fun p => p.1.2) (hx m n θ t)
    refine ⟨⟨(s, q), hlocal C s q fun n t => ?_⟩,
      fun n t => Subtype.ext (Prod.ext (hs n t) (hq n t)), fun p hp => Subtype.ext (Prod.ext
        (hs' _ fun n t => congrArg (fun p => p.1.1) (hp n t))
        (hq' _ fun n t => congrArg (fun p => p.1.2) (hp n t)))⟩
    rw [hq n t, show t ≫ s = (x n t).1.1 from hs n t]
    exact (x n t).2
  have h₀ : ∀ (n : ℕ), IsEmpty (Δ[n] ⟶ ((⊥ : L.Subcomplex) : SSet.{u})) :=
    fun n => ⟨fun t => (yonedaEquiv t).2.elim⟩
  obtain ⟨e, -, -⟩ := hΦ ((⊥ : L.Subcomplex) : SSet.{u}) (fun n t => (h₀ n).false t |>.elim)
    fun m n θ t => ((h₀ n).false t).elim
  obtain ⟨p, -, hp⟩ := hΦ'.exists_lift hY (fun _ p => p.1.1) (fun _ _ => rfl) (𝟙 L) ⊥
    ⟨((⊥ : L.Subcomplex).ι, e), hlocal _ _ _ fun n t => ((h₀ n).false t).elim⟩
    (Category.comp_id _).symm fun n x hx _ b hb => by
      obtain ⟨⟨s, q⟩, hq⟩ := b
      obtain rfl : s = ∂Δ[n].ι ≫ yonedaEquiv.symm x := hb.trans (Category.comp_id (∂Δ[n].ι ≫ yonedaEquiv.symm x))
      obtain ⟨c, hc, hcP⟩ := hfill n x hx q hq
      exact ⟨⟨(yonedaEquiv.symm x, c), hcP⟩, Subtype.ext (Prod.ext rfl hc),
        (Category.comp_id _).symm⟩
  obtain ⟨⟨s, q⟩, hq⟩ := p
  obtain rfl : s = 𝟙 L := hp
  exact ⟨q, hq⟩

end IsSheafOnSimplices

end SSet
