import Canon.Lemmas.GeometricCanonicalBasis.Sink.PositionBasis
import Canon.Lemmas.GeometricCanonicalBasis.Sink.PositionRank

/-!
# Flags of subbundles in a fixed position

A partial flag `V` with `m` steps and a subbundle `S` of the trivial bundle define a flag `W` with
`2 m` steps: first the sums of the steps of `V` with `S`, then their intersections with `S`. We
describe this position by conditions that are compatible with morphisms of schemes, and show that
the flags `V` that belong to a given `W` are described by affine coordinates.
-/

universe u

open CategoryTheory AlgebraicGeometry Module

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A homomorphism of rings is compatible with linear combinations of vectors. -/
theorem comp_sum_smul {R S J κ : Type*} [CommRing R] [CommRing S] [Fintype J] (φ : R →+* S)
    (x : J → R) (b : J → κ → R) : φ ∘ ∑ j, x j • b j = ∑ j, φ (x j) • (φ ∘ b j) := by
  ext a
  simp

variable {m n : ℕ} {μ : Fin m → ℕ} {μ' : Fin (m + m) → ℕ} {T T' : Scheme.{u}}

namespace BundleFlag

/-- The flag `W` consists of the sums of the steps of the flag `V` with the subbundle in the middle
of `W`, and of their intersections with it. Only one inclusion of each pair is asked: by the ranks
the others follow if the types fit, that is `μ' r + μ' (m + r) = μ r`. -/
structure InPosition (V : BundleFlag n μ T) (W : BundleFlag n μ' T) : Prop where
  step_add_le (t : T) (r : ℕ) : W.step t (m + r) ≤ V.step t r
  step_le (t : T) (r : ℕ) : W.step t r ≤ V.step t r ⊔ W.step t m

/-- A step of the pull-back of a flag is spanned by the image of the step of the flag. -/
theorem step_pullback (V : BundleFlag n μ T) (f : T' ⟶ T) (t : T') (r : ℕ) :
    (V.pullback f).step t r = Submodule.span (T'.presheaf.stalk t)
      ((f.stalkMap t ∘ ·) '' (V.step (f t) r : Set (Fin n → T.presheaf.stalk (f t)))) :=
  rfl

/-- Pull-backs of flags in position are in position. -/
theorem InPosition.pullback {V : BundleFlag n μ T} {W : BundleFlag n μ' T} (h : V.InPosition W)
    (f : T' ⟶ T) : (V.pullback f).InPosition (W.pullback f) where
  step_add_le t r := Submodule.span_mono (Set.image_mono (h.step_add_le (f t) r))
  step_le t r := (Submodule.span_mono (Set.image_mono (h.step_le (f t) r))).trans_eq
    (span_comp_image_sup (f.stalkMap t).hom _ _)

/-- The steps of a flag decrease. -/
theorem step_antitone (V : BundleFlag n μ T) (t : T) : Antitone (V.step t) := by
  obtain ⟨b, hb⟩ := V.exists_basis_stalk t
  intro r s h
  rw [V.step_eq_flagStep hb, V.step_eq_flagStep hb]
  exact flagStep_antitone _ _ h

/-- A flag is determined by its steps. -/
theorem ext_step {V V' : BundleFlag n μ T} (h : ∀ t r, V.step t r = V'.step t r) : V = V' := by
  ext t r : 3
  rw [← step_val, ← step_val, h]

/-- The flag `V` belongs to the coordinates `c` and the basis that is given by the columns of
`G`. -/
def HasCoordinates (V : BundleFlag n μ T) (G : Matrix (Fin n) (Σ r, Fin (μ' r)) Γ(T, ⊤))
    (c : PositionIndex μ' → Γ(T, ⊤)) : Prop :=
  ∀ t r, V.step t r =
    flagStep foldLevel (fun j => T.presheaf.germ ⊤ t trivial ∘ positionVector G.col c j) r

/-- The coordinates of the pull-back of a flag are the pull-backs of its coordinates. -/
theorem HasCoordinates.pullback {V : BundleFlag n μ T}
    {G : Matrix (Fin n) (Σ r, Fin (μ' r)) Γ(T, ⊤)} {c : PositionIndex μ' → Γ(T, ⊤)}
    (h : V.HasCoordinates G c) (f : T' ⟶ T) :
    (V.pullback f).HasCoordinates (G.map f.appTop) (f.appTop ∘ c) := by
  intro t r
  rw [step_pullback, h]
  refine (flagStep_comp (f.stalkMap t).hom _ _ r).trans ?_
  congr 1
  ext j a
  refine (Scheme.Hom.germ_stalkMap_apply f ⊤ t trivial _).trans ?_
  exact congrArg _ (congrFun (positionVector_comp f.appTop.hom G.col c j) a)

/-- A vector of functions that lies in a step of a flag at a point does so near this point. -/
theorem exists_opens_mem_step (V : BundleFlag n μ T) {t : T} {U : T.Opens} (ht : t ∈ U)
    {v : Fin n → Γ(T, U)} {r : ℕ} (hv : T.presheaf.germ U t ht ∘ v ∈ V.step t r) :
    ∃ (U' : T.Opens) (hU : U' ≤ U), t ∈ U' ∧
      ∀ s (hs : s ∈ U'), T.presheaf.germ U s (hU hs) ∘ v ∈ V.step s r := by
  obtain ⟨U₁, ht₁, b, hb⟩ := V.exists_basis t
  let U₂ := U ⊓ U₁
  have ht₂ : t ∈ U₂ := ⟨ht, ht₁⟩
  obtain ⟨b₂, hb₂⟩ := exists_basis_comp (T.presheaf.map (homOfLE (inf_le_right : U₂ ≤ U₁)).op).hom b
  let v₂ : Fin n → Γ(T, U₂) := T.presheaf.map (homOfLE (inf_le_left : U₂ ≤ U)).op ∘ v
  have hv₂ (s : T) (hs : s ∈ U₂) : T.presheaf.germ U s hs.1 ∘ v =
      ∑ j, T.presheaf.germ U₂ s hs (b₂.repr v₂ j) • (T.presheaf.germ U₂ s hs ∘ b₂ j) := by
    refine Eq.trans ?_ (comp_sum_smul (T.presheaf.germ U₂ s hs).hom _ _)
    rw [b₂.sum_repr]
    ext a
    exact (TopCat.Presheaf.germ_res_apply T.presheaf _ s hs (v a)).symm
  have hstep (s : T) (hs : s ∈ U₂) :
      V.step s r = flagStep level (fun j => T.presheaf.germ U₂ s hs ∘ b₂ j) r := by
    refine V.step_eq_flagStep (fun r => (hb s hs.2 r).trans ?_) r
    refine congrArg (Submodule.span _) (Set.image_congr fun j _ => ?_)
    ext a
    rw [hb₂]
    exact (TopCat.Presheaf.germ_res_apply T.presheaf _ s hs (b j a)).symm
  have hx (j) : ∃ (W : T.Opens) (hW : W ≤ U₂), t ∈ W ∧ ∀ s (hs : s ∈ W), level j < r →
      T.presheaf.germ U₂ s (hW hs) (b₂.repr v₂ j) = 0 := by
    by_cases hj : level j < r
    · obtain ⟨b₃, hb₃⟩ := exists_basis_comp (T.presheaf.germ U₂ t ht₂).hom b₂
      have hb₃' : ⇑b₃ = fun j => T.presheaf.germ U₂ t ht₂ ∘ b₂ j := funext hb₃
      rw [hstep t ht₂, ← hb₃'] at hv
      have := eq_zero_of_mem_flagStep b₃ ((hv₂ t ht₂).trans (by rw [hb₃'])) hv hj
      obtain ⟨W, htW, i, i', e⟩ := T.presheaf.germ_eq t ht₂ ht₂ (b₂.repr v₂ j) 0
        (this.trans (map_zero _).symm)
      refine ⟨W, i.le, htW, fun s hs _ => ?_⟩
      rw [← TopCat.Presheaf.germ_res_apply T.presheaf i s hs, e, map_zero, map_zero]
    · exact ⟨U₂, le_rfl, ht₂, fun _ _ h => absurd h hj⟩
  choose W hW htW hx using hx
  refine ⟨U₂ ⊓ ⟨⋂ j, W j, isOpen_iInter_of_finite fun j => (W j).2⟩, inf_le_left.trans inf_le_left,
    ⟨ht₂, Set.mem_iInter.2 htW⟩, fun s hs => ?_⟩
  rw [hstep s hs.1, hv₂ s hs.1]
  refine sum_mem fun j _ => ?_
  by_cases hj : level j < r
  · rw [hx j s (Set.mem_iInter.1 hs.2 j) hj, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (mem_flagStep _ _ (not_lt.1 hj))

/-- A flag is determined by a basis with members in the right steps. -/
theorem step_eq_of_mem (hμ : ∀ r, μ' (Fin.castAdd m r) + μ' (Fin.natAdd m r) = μ r)
    (V : BundleFlag n μ T) {t : T}
    (f : Basis (Σ r, Fin (μ' r)) (T.presheaf.stalk t) (Fin n → T.presheaf.stalk t))
    (hf : ∀ j, f j ∈ V.step t (foldLevel j)) (r : ℕ) : V.step t r = flagStep foldLevel f r := by
  obtain ⟨e, he⟩ := exists_equiv_foldLevel hμ
  obtain ⟨v, hv⟩ := V.exists_basis_stalk t
  have hf' : ⇑(f.reindex e.symm) = f ∘ e := by ext; simp
  rw [V.step_eq_flagStep hv, ← flagStep_comp_equiv he, ← hf']
  refine (flagStep_eq_of_le _ v (fun r => ?_) r).symm
  rw [hf', flagStep_comp_equiv he, ← V.step_eq_flagStep hv]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, hj, rfl⟩
  exact V.step_antitone t hj (hf j)

/-- A flag in the given position to `W` is described by coordinates, for every adapted basis of
`W`. -/
theorem InPosition.existsUnique (hμ : ∀ r, μ' (Fin.castAdd m r) + μ' (Fin.natAdd m r) = μ r)
    {V : BundleFlag n μ T} {W : BundleFlag n μ' T} (h : V.InPosition W)
    {G : Matrix (Fin n) (Σ r, Fin (μ' r)) Γ(T, ⊤)} {G' : Matrix (Σ r, Fin (μ' r)) (Fin n) Γ(T, ⊤)}
    (hG : W.IsAdapted G G') :
    ∃! c : PositionIndex μ' → Γ(T, ⊤), V.HasCoordinates G c := by
  choose g hg using hG.exists_basis
  have hgW (t : T) (r : ℕ) : W.step t r = flagStep level (g t) r := (hg t) ▸ hG.step t r
  choose c hc using fun t => exists_positionVector_mem (g t) (V := V.step t)
    (fun r => hgW t (m + r) ▸ h.step_add_le t r)
    (fun r => hgW t r ▸ hgW t m ▸ h.step_le t r)
  have hV (t : T) {c' : PositionIndex μ' → T.presheaf.stalk t}
      (hc' : ∀ j, positionVector (g t) c' j ∈ V.step t (foldLevel j)) (r : ℕ) :
      V.step t r = flagStep foldLevel (positionVector (g t) c') r := by
    obtain ⟨f, hf⟩ := exists_basis_positionVector (g t) c'
    rw [← hf]
    exact V.step_eq_of_mem hμ f (fun j => hf ▸ hc' j) r
  have huniq (t : T) {c' : PositionIndex μ' → T.presheaf.stalk t}
      (hc' : ∀ j, positionVector (g t) c' j ∈ V.step t (foldLevel j)) : c' = c t :=
    positionVector_injective (g t) fun r => (hV t hc' r).symm.trans (hV t (hc t) r)
  have hgerm (t : T) (c' : PositionIndex μ' → Γ(T, ⊤)) (j) :
      T.presheaf.germ ⊤ t trivial ∘ positionVector G.col c' j =
        positionVector (g t) (T.presheaf.germ ⊤ t trivial ∘ c') j := by
    rw [hg]
    exact positionVector_comp (T.presheaf.germ ⊤ t trivial).hom _ _ _
  have hloc (x : PositionIndex μ') :
      ∃ s : Γ(T, ⊤), ∀ t, T.presheaf.germ ⊤ t trivial s = c t x := by
    refine exists_section_of_germ (fun t => c t x) fun t => ?_
    choose U hU s hs using fun y => T.presheaf.exists_germ_eq (c t y)
    let W : T.Opens := ⟨⋂ y, U y, isOpen_iInter_of_finite fun y => (U y).2⟩
    have hW (y) : W ≤ U y := Set.iInter_subset _ y
    have htW : t ∈ W := Set.mem_iInter.2 hU
    let C : PositionIndex μ' → Γ(T, W) := fun y => T.presheaf.map (homOfLE (hW y)).op (s y)
    let v := positionVector (fun j a => T.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (G a j)) C
    have hv (t' : T) (ht' : t' ∈ W) (j) : T.presheaf.germ W t' ht' ∘ v j =
        positionVector (g t') (T.presheaf.germ W t' ht' ∘ C) j := by
      refine (positionVector_comp (T.presheaf.germ W t' ht').hom _ _ _).trans ?_
      congr 1
      rw [hg]
      ext j a
      exact TopCat.Presheaf.germ_res_apply T.presheaf _ t' ht' _
    have hCt : T.presheaf.germ W t htW ∘ C = c t := funext fun y =>
      (TopCat.Presheaf.germ_res_apply T.presheaf _ t htW _).trans (hs y)
    choose U' hU' htU' hmem using fun j => V.exists_opens_mem_step htW (v := v j)
      (r := foldLevel j) (by rw [hv, hCt]; exact hc t j)
    let W' : T.Opens := ⟨⋂ j, U' j, isOpen_iInter_of_finite fun j => (U' j).2⟩
    refine ⟨W ⊓ W', ⟨htW, Set.mem_iInter.2 htU'⟩,
      T.presheaf.map (homOfLE inf_le_left).op (C x), fun t' ht' => ?_⟩
    refine (TopCat.Presheaf.germ_res_apply T.presheaf _ t' ht' _).trans ?_
    refine congrFun (huniq t' (c' := T.presheaf.germ W t' ht'.1 ∘ C) fun j => ?_) x
    rw [← hv]
    exact hmem j t' (Set.mem_iInter.1 ht'.2 j)
  choose C hC using hloc
  have hCt (t : T) : T.presheaf.germ ⊤ t trivial ∘ C = c t := funext fun x => hC x t
  refine ⟨C, fun t r => ?_, fun C' hC' => funext fun x => section_ext fun t => ?_⟩
  · simp only [hgerm, hCt]
    exact hV t (hc t) r
  · rw [hC]
    refine congrFun (huniq t (c' := T.presheaf.germ ⊤ t trivial ∘ C') fun j => ?_) x
    rw [hC', ← hgerm]
    exact mem_flagStep _ _ le_rfl

/-- A basis of functions that is sorted into blocks gives a flag. -/
theorem exists_step_eq {J : Type*} {ρ : J → ℕ} {e : (Σ r, Fin (μ r)) ≃ J}
    (he : ∀ j, ρ (e j) = level j) (f : Basis J Γ(T, ⊤) (Fin n → Γ(T, ⊤))) :
    ∃ V : BundleFlag n μ T, ∀ t r,
      V.step t r = flagStep ρ (fun j => T.presheaf.germ ⊤ t trivial ∘ f j) r := by
  let V : BundleFlag n μ T :=
    { sub := fun t r => flagStep ρ (fun j => T.presheaf.germ ⊤ t trivial ∘ f j) r
      exists_basis := fun t => ⟨⊤, trivial, f.reindex e.symm, fun s hs r => by
        rw [← flagStep_comp_equiv he]
        simp only [Basis.reindex_apply, Equiv.symm_symm]
        rfl⟩ }
  refine ⟨V, fun t r => ?_⟩
  rw [← flagStep_comp_equiv he]
  exact V.step_eq_flagStep (fun r => (flagStep_comp_equiv he _ _).symm) r

/-- The columns of an adapted matrix form a basis. -/
theorem IsAdapted.exists_basis_col {V : BundleFlag n μ T}
    {G : Matrix (Fin n) (Σ r, Fin (μ r)) Γ(T, ⊤)} {G' : Matrix (Σ r, Fin (μ r)) (Fin n) Γ(T, ⊤)}
    (h : V.IsAdapted G G') :
    ∃ g : Basis (Σ r, Fin (μ r)) Γ(T, ⊤) (Fin n → Γ(T, ⊤)), ⇑g = G.col := by
  refine ⟨.ofEquivFun (Matrix.toLin'OfInv h.mul_inv h.inv_mul), ?_⟩
  ext j a
  rw [Basis.coe_ofEquivFun]
  simp [Matrix.toLin'OfInv]

/-- All coordinates belong to a flag. -/
theorem exists_inPosition (hμ : ∀ r, μ' (Fin.castAdd m r) + μ' (Fin.natAdd m r) = μ r)
    {W : BundleFlag n μ' T} {G : Matrix (Fin n) (Σ r, Fin (μ' r)) Γ(T, ⊤)}
    {G' : Matrix (Σ r, Fin (μ' r)) (Fin n) Γ(T, ⊤)} (hG : W.IsAdapted G G')
    (c : PositionIndex μ' → Γ(T, ⊤)) :
    ∃ V : BundleFlag n μ T, V.InPosition W ∧ V.HasCoordinates G c := by
  obtain ⟨e, he⟩ := exists_equiv_foldLevel hμ
  obtain ⟨g, hg⟩ := hG.exists_basis_col
  obtain ⟨f, hf⟩ := exists_basis_positionVector g c
  obtain ⟨V, hV⟩ := exists_step_eq he f
  rw [hf, hg] at hV
  have hc (t : T) (j) : T.presheaf.germ ⊤ t trivial ∘ positionVector G.col c j =
      positionVector (fun j a => T.presheaf.germ ⊤ t trivial (G a j))
        (T.presheaf.germ ⊤ t trivial ∘ c) j :=
    positionVector_comp (T.presheaf.germ ⊤ t trivial).hom _ _ _
  refine ⟨V, ⟨fun t r => ?_, fun t r => ?_⟩, hV⟩
  · simp only [hV, hc, hG.step]
    exact flagStep_add_le_positionVector _ _ r
  · simp only [hV, hc, hG.step]
    exact flagStep_le_positionVector_sup _ _ r

/-- At a point the flag `W` has a basis for which `V` is the flag with suitable coefficients. -/
theorem InPosition.exists_basis (hμ : ∀ r, μ' (Fin.castAdd m r) + μ' (Fin.natAdd m r) = μ r)
    {V : BundleFlag n μ T} {W : BundleFlag n μ' T} (h : V.InPosition W) (t : T) :
    ∃ (g : Basis (Σ r, Fin (μ' r)) (T.presheaf.stalk t) (Fin n → T.presheaf.stalk t))
      (c : PositionIndex μ' → T.presheaf.stalk t), (∀ r, W.step t r = flagStep level g r) ∧
        ∀ r, V.step t r = flagStep foldLevel (positionVector g c) r := by
  obtain ⟨g, hg⟩ := W.exists_basis_stalk t
  have hgW := W.step_eq_flagStep hg
  obtain ⟨c, hc⟩ := exists_positionVector_mem g (V := V.step t)
    (fun r => hgW (m + r) ▸ h.step_add_le t r) (fun r => hgW r ▸ hgW m ▸ h.step_le t r)
  obtain ⟨f, hf⟩ := exists_basis_positionVector g c
  exact ⟨g, c, hgW, fun r => hf ▸ V.step_eq_of_mem hμ f (fun j => hf ▸ hc j) r⟩

/-- Up to the number `m`, the steps of `V` lie in those of `W`. -/
theorem InPosition.le (hμ : ∀ r, μ' (Fin.castAdd m r) + μ' (Fin.natAdd m r) = μ r)
    {V : BundleFlag n μ T} {W : BundleFlag n μ' T} (h : V.InPosition W) (t : T) {r : ℕ}
    (hr : r ≤ m) : V.step t r ≤ W.step t r := by
  obtain ⟨g, c, hg, hc⟩ := h.exists_basis hμ t
  rw [hc, hg]
  exact positionVector_flagStep_le _ _ hr

/-- The intersection of the step `r` of `V` with the middle of `W` lies in the step `m + r` of
`W`. -/
theorem InPosition.inf_le (hμ : ∀ r, μ' (Fin.castAdd m r) + μ' (Fin.natAdd m r) = μ r)
    {V : BundleFlag n μ T} {W : BundleFlag n μ' T} (h : V.InPosition W) (t : T) (r : ℕ) :
    V.step t r ⊓ W.step t m ≤ W.step t (m + r) := by
  obtain ⟨g, c, hg, hc⟩ := h.exists_basis hμ t
  rw [hc, hg, hg]
  exact positionVector_flagStep_inf_le g c r

/-- The flag `W` is determined by `V` and the subbundle in the middle of `W`. -/
theorem InPosition.eq (hμ : ∀ r, μ' (Fin.castAdd m r) + μ' (Fin.natAdd m r) = μ r)
    {V : BundleFlag n μ T} {W W' : BundleFlag n μ' T} (h : V.InPosition W) (h' : V.InPosition W')
    (hm : ∀ t, W.step t m = W'.step t m) : W = W' := by
  have key {W W' : BundleFlag n μ' T} (h : V.InPosition W) (h' : V.InPosition W')
      (hm : ∀ t, W.step t m = W'.step t m) (t : T) (r : ℕ) : W.step t r ≤ W'.step t r := by
    rcases le_total r m with hr | hr
    · exact (h.step_le t r).trans (sup_le (h'.le hμ t hr) (hm t ▸ W'.step_antitone t hr))
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hr
      exact (le_inf (h.step_add_le t r) (hm t ▸ W.step_antitone t (Nat.le_add_right m r))).trans
        (h'.inf_le hμ t r)
  refine ext_step fun t r => ?_
  exact le_antisymm (key h h' hm t r) (key h' h (fun t => (hm t).symm) t r)

end BundleFlag

end ComparisonTheorems.GeometricCanonicalBasis
