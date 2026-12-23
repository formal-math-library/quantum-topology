import Canon.Lemmas.InfinityCat.MarkedCylinderCriterion

/-!
# Extension of coCartesian sections from a simplicial subset

Let `A` be a simplicial subset of `B`, `r : W ⟶ B` a map with a section over `A` and
`e : W ⊗ Δ[1] ⟶ B` a homotopy from `r` to a map into `A` that is stationary on the section.
CoCartesian sections extend from `A` to `B` once they extend over the cylinders of `r`: extend
over the cylinder from its end `1`, where the given section determines the values, and correct the
restriction to the base along the homotopy on the section by transport.

This is the form in which sections are right Kan extended from a full simplicial subset, with `W`
the arrows into it.

## Main results

* `InfinityCat.MappingFamily.isStablyExtendable_of_cylinder`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.MappingFamily

variable {X S W B : SSet.{u}} {p : X ⟶ S} {r : W ⟶ B} [Quasicategory S]

/-- CoCartesian sections extend from a simplicial subset onto which a map to the base is deformed,
when they extend over the cylinders of that map. -/
theorem isStablyExtendable_of_cylinder (hp : IsCoCartesianFibration p) (A : B.Subcomplex)
    (σ : (A : SSet.{u}) ⟶ W) (hσ : σ ≫ r = A.ι) (e : W ⊗ Δ[1] ⟶ B) (he₀ : ι₀ ≫ e = r)
    (he₁ : Subcomplex.range (ι₁ ≫ e) ≤ A) (hσe : σ ▷ Δ[1] ≫ e = fst _ _ ≫ A.ι) (v : B ⟶ S)
    (hvertex : ∀ b : Δ[0] ⟶ B, MarkedPair.Extends p
      (desc r b (e ≫ v) v (by rw [← Category.assoc, he₀])) (top r b) ⊤)
    (hdef : ∀ (n : ℕ) (y : Δ[n + 1] ⟶ B),
      ∃ H : Δ[1] ⊗ (family r y : SSet.{u}) ⟶ (family r y : SSet.{u}),
        lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H = 𝟙 _ ∧
        Subcomplex.range (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H) ≤
          (Subcomplex.ofSimplex (firstVertex (n + 1))).preimage (toBase r y) ∧
        Subcomplex.range (Δ[1] ◁ ((Subcomplex.ofSimplex (firstVertex (n + 1))).preimage
          (toBase r y)).ι ≫ H) ≤
          (Subcomplex.ofSimplex (firstVertex (n + 1))).preimage (toBase r y)) :
    IsStablyExtendable p A (Set.univ : Set (B _⦋1⦌)) v := by
  have hv : ι₀ ≫ e ≫ v = r ≫ v := by rw [← Category.assoc, he₀]
  have hC : MarkedPair.Extends p (desc r (𝟙 B) (e ≫ v) v hv) (top r (𝟙 B)) ⊤ :=
    extends_top r (e ≫ v) v hv (extends_cell (e ≫ v) v hv hp hvertex hdef) (𝟙 B)
  rw [← MarkedPair.extends_iff_isStablyExtendable]
  refine ⟨le_top, fun T T' f hf => ?_⟩
  let N : (B ⊗ T).Subcomplex := MarkedPair.rim A ⊤ T'
  -- the projection of the cylinder to the base
  let π : cylinder r (𝟙 B) ⟶ B := desc r (𝟙 B) e (𝟙 B) (by rw [he₀, Category.comp_id])
  have hπv : π ≫ v = desc r (𝟙 B) (e ≫ v) v hv := by
    apply pushout.hom_ext
    · change inl r (𝟙 B) ≫ _ = inl r (𝟙 B) ≫ _
      rw [inl_desc_assoc, inl_desc]
    · change inr r (𝟙 B) ≫ _ = inr r (𝟙 B) ≫ _
      rw [inr_desc_assoc, inr_desc]
      simp
  have hπr : ∀ {Δ} (k : B.obj Δ), π.app Δ ((inr r (𝟙 B)).app Δ k) = k := fun {Δ} k =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (inr_desc r (𝟙 B) e (𝟙 B) (by rw [he₀, Category.comp_id])) Δ) k
  have hπl : ∀ {Δ} (x : ((family r (𝟙 B) : SSet.{u}) ⊗ Δ[1]).obj Δ),
      π.app Δ ((inl r (𝟙 B)).app Δ x) = e.app Δ (x.1.1.1, x.2) := fun {Δ} x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (inl_desc r (𝟙 B) e (𝟙 B) (by rw [he₀, Category.comp_id])) Δ) x
  let M : ((cylinder r (𝟙 B)) ⊗ T).Subcomplex := MarkedPair.rim (top r (𝟙 B)) ⊤ T'
  let q : (M : SSet.{u}) ⟶ (N : SSet.{u}) := Subcomplex.lift (M.ι ≫ π ▷ T) (by
    rintro Δ _ ⟨⟨⟨c, t⟩, hc⟩, rfl⟩
    refine MarkedPair.mem_rim.2 ⟨trivial, (MarkedPair.mem_rim.1 hc).2.imp id ?_⟩
    rintro ⟨w, rfl⟩
    exact he₁ _ ⟨w.1.1, (hπl (w, endSimplex Δ 1)).symm⟩)
  obtain ⟨G, hG, hGf⟩ := hC.2 T T' (q ≫ f) ⟨by
    rw [Category.assoc, hf.comp, ← hπv]; rfl, fun d hd => hf.edge (q.app _ d) hd⟩
  -- the restriction to the base
  let G' : cylinder r (𝟙 B) ⊗ T ⟶ X :=
    Subcomplex.lift (B := MarkedPair.over T ⊤) (𝟙 _) (fun Δ x _ => Set.mem_univ _) ≫ G
  let F₁ : B ⊗ T ⟶ X := inr r (𝟙 B) ▷ T ≫ G'
  have hG'p : ∀ {Δ} (x : (cylinder r (𝟙 B) ⊗ T).obj Δ),
      p.app Δ (G'.app Δ x) = v.app Δ (π.app Δ x.1) := fun {Δ} x =>
    (hG.app_eq ⟨x, Set.mem_univ _⟩).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hπv.symm Δ) x.1)
  have hG'f : ∀ {Δ} (x : (cylinder r (𝟙 B) ⊗ T).obj Δ) (hx : x ∈ M.obj Δ)
      (hx' : (π.app Δ x.1, x.2) ∈ N.obj Δ), G'.app Δ x = f.app Δ ⟨(π.app Δ x.1, x.2), hx'⟩ :=
    fun {Δ} x hx _ => hGf Δ x hx
  -- the section as a map to the family
  let σ' : (A : SSet.{u}) ⟶ (family r (𝟙 B) : SSet.{u}) := Subcomplex.lift (lift σ A.ι) (by
    rintro Δ _ ⟨a, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ Δ) a)
  let sec : ∀ Δ, (A : SSet.{u}).obj Δ → (Δ[1] : SSet.{u}).obj Δ → (cylinder r (𝟙 B)).obj Δ :=
    fun Δ a i => (inl r (𝟙 B)).app Δ (σ'.app Δ a, i)
  have hπsec : ∀ Δ a i, π.app Δ (sec Δ a i) = a.1 := fun Δ a i =>
    (hπl _).trans (ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app hσe Δ)
      ((a, i) : ((A : SSet.{u}) ⊗ Δ[1]).obj Δ))
  have hsec_nat : ∀ {Δ Δ'} (θ : Δ ⟶ Δ') (a : (A : SSet.{u}).obj Δ) (i),
      (cylinder r (𝟙 B)).map θ (sec Δ a i) =
        sec Δ' ((A : SSet.{u}).map θ a) ((Δ[1] : SSet.{u}).map θ i) := fun {Δ Δ'} θ a i =>
    (NatTrans.naturality_apply (inl r (𝟙 B)) θ _).symm.trans
      (congrArg (fun z => (inl r (𝟙 B)).app Δ' (z, (Δ[1] : SSet.{u}).map θ i))
        (NatTrans.naturality_apply σ' θ a).symm)
  have hagree : ∀ {Δ} (x : (N : SSet.{u}).obj Δ) (hx : x.1.1 ∈ A.obj Δ) (i),
      x.1.2 ∈ T'.obj Δ → G'.app Δ (sec Δ ⟨_, hx⟩ i, x.1.2) = f.app Δ x := fun {Δ} x hx i ht => by
    refine (hG'f _ (MarkedPair.mem_rim.2 ⟨trivial, Or.inl ht⟩) ((hπsec Δ ⟨_, hx⟩ i).symm ▸ x.2)).trans ?_
    exact congrArg (fun z => f.app Δ z) (Subtype.ext (Prod.ext (hπsec Δ ⟨_, hx⟩ i) rfl))
  classical
  let val : ∀ Δ, (Δ[1] ⊗ (N : SSet.{u})).obj Δ → X.obj Δ := fun Δ z =>
    if hx : z.2.1.1 ∈ A.obj Δ then G'.app Δ (sec Δ ⟨_, hx⟩ z.1, z.2.1.2) else f.app Δ z.2
  have hT' : ∀ {Δ} (x : (N : SSet.{u}).obj Δ), x.1.1 ∉ A.obj Δ → x.1.2 ∈ T'.obj Δ :=
    fun x hx => (MarkedPair.mem_rim.1 x.2).2.resolve_right hx
  let H : Δ[1] ⊗ (N : SSet.{u}) ⟶ X :=
    { app := fun Δ => ↾(val Δ)
      naturality := fun Δ Δ' θ => by
        ext z
        change val Δ' ((Δ[1] ⊗ (N : SSet.{u})).map θ z) = X.map θ (val Δ z)
        by_cases hx : z.2.1.1 ∈ A.obj Δ
        · have hθ : ((Δ[1] ⊗ (N : SSet.{u})).map θ z).2.1.1 ∈ A.obj Δ' := A.map θ hx
          simp only [val, dif_pos hx, dif_pos hθ]
          refine Eq.trans ?_ (NatTrans.naturality_apply G' θ _)
          exact congrArg (fun c => G'.app Δ' (c, T.map θ z.2.1.2))
            (hsec_nat θ ⟨_, hx⟩ z.1).symm
        · simp only [val, dif_neg hx]
          refine Eq.trans ?_ (NatTrans.naturality_apply f θ _)
          split_ifs with hθ
          · exact hagree ((N : SSet.{u}).map θ z.2) hθ _ (T'.map θ (hT' _ hx))
          · rfl }
  have hGF₁ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (N : SSet.{u})) ≫ H = N.ι ≫ F₁ := by
    ext Δ x
    change val Δ (endSimplex Δ 0, x) = G'.app Δ ((inr r (𝟙 B)).app Δ x.1.1, x.1.2)
    simp only [val]
    split_ifs with hx
    · refine congrArg (fun c => G'.app Δ (c, x.1.2)) ?_
      exact (inl_eq_inr_iff (r := r) (y := 𝟙 B) _ _).2 ⟨rfl, rfl⟩
    · refine Eq.symm ((hG'f _ (MarkedPair.mem_rim.2 ⟨trivial, Or.inl (hT' x hx)⟩)
        ((hπr x.1.1).symm ▸ x.2)).trans ?_)
      exact congrArg (fun z => f.app Δ z) (Subtype.ext (Prod.ext (hπr x.1.1) rfl))
  have hHp : H ≫ p = Δ[1] ◁ N.ι ≫ snd _ _ ≫ fst B T ≫ v := by
    ext Δ z
    change p.app Δ (val Δ z) = v.app Δ z.2.1.1
    simp only [val]
    split_ifs with hx
    · exact (hG'p _).trans (congrArg (v.app Δ) (hπsec _ _ _))
    · exact hf.app_eq z.2
  obtain ⟨l, hlp, hlN, hl₀, hlE⟩ := hp.exists_transport_of_mono N.ι F₁
    (snd _ _ ≫ fst B T ≫ v) H
    (by
      ext Δ x
      exact ((hG'p ((inr r (𝟙 B)).app Δ x.1, x.2)).trans (congrArg (v.app Δ) (hπr x.1))).symm)
    hHp hGF₁
    (fun k => by
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const]
      change IsCoCartesianEdge p (val _ (_, (N : SSet.{u}).σ 0 k))
      simp only [val]
      split_ifs with hx
      · exact hG.edge ⟨_, Set.mem_univ _⟩ ⟨k.1.2, rfl⟩
      · exact isCoCartesianEdge_app_σ hp.1 f k)
  refine ⟨(MarkedPair.over T ⊤).ι ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l,
    ⟨by rw [Category.assoc, Category.assoc, hlp]; rfl, fun d hd => ?_⟩, fun Δ x hx => ?_⟩
  · have hb : IsCoCartesianEdge p
        (l.app _ ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), d.1)) := by
      have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ _) d.1
      refine (congrArg (IsCoCartesianEdge p) ?_).mp
        (hG.edge ⟨((inr r (𝟙 B)).app _ d.1.1, d.1.2), Set.mem_univ _⟩ hd : IsCoCartesianEdge p
          (F₁.app _ d.1))
      refine h0.symm.trans (congrArg (fun w => l.app _ w) (Prod.ext ?_ rfl))
      exact const_app_one (A := B ⊗ T) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) d.1
    have hv' := isCoCartesianEdge_end_one hp.1 l d.1 (fun i => by
      have h0 := hlE ((B ⊗ T).δ i d.1)
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const] at h0
      exact h0) hb
    refine (congrArg (fun w => IsCoCartesianEdge p (l.app _ w)) (Prod.ext ?_ rfl)).mp hv'
    exact (const_app_one (A := B ⊗ T) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) d.1).symm
  · refine (ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app hlN Δ)
      ((endSimplex Δ 1, ⟨x, hx⟩) : (Δ[1] ⊗ (N : SSet.{u})).obj Δ)).trans ?_
    change val Δ (endSimplex Δ 1, ⟨x, hx⟩) = _
    simp only [val]
    split_ifs with hxA
    · refine (hG'f _ (MarkedPair.mem_rim.2 ⟨trivial, Or.inr ((inl_mem_top _).2 rfl)⟩)
        ((hπsec Δ ⟨x.1, hxA⟩ _).symm ▸ hx)).trans ?_
      exact congrArg (fun z => f.app Δ z) (Subtype.ext (Prod.ext (hπsec Δ ⟨x.1, hxA⟩ _) rfl))
    · rfl

end InfinityCat.MappingFamily
