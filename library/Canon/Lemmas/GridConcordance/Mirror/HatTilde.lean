/-
The filtered tilde complex of a grid diagram of a knot from a model of its hat complex.
-/
import Canon.Lemmas.GridConcordance.Algebra.TensorEquivalence
import Canon.Lemmas.GridConcordance.Kunneth.MonomialHat
import Canon.Lemmas.GridConcordance.Mirror.TildeComplex
import Canon.Lemmas.GridConcordance.Mirror.VariableQuotient

/-!
# The tilde complex from the hat complex

Let `G` be a grid diagram of a knot with `n` columns and let a graded filtered complex on a set of
generators map to `Ĉ(G)`, bijectively on the homology of every level and degree.  Setting the
other `n - 1` variables to zero one at a time, each of which is null-homotopic by a map of
bidegree `(-1, -1)`, gives such a map from the tensor product of that complex with `n - 1` copies
of `F₂[0,0] ⊕ F₂[-1,-1]` to the filtered tilde complex.

## Main definitions

* `GridConcordance.copiesDifferential β D`: the sum of copies of a complex indexed by `β`.

## Main results

* `GridConcordance.exists_isLevelQuasiIso_tilde`: the map to the tilde complex.
-/

open MonomialGenerators Grid Grid.Diagram

namespace GridConcordance

section Generators

variable {κ β γ : Type*}

/-- The span of the generators satisfying `P` as a group: the form in which `IsLevelQuasiIso`
takes `degreePiece` and `levelPiece`. -/
noncomputable abbrev spanGroup (P : κ → Prop) : AddSubgroup (κ →₀ ZMod 2) :=
  (Finsupp.supported (ZMod 2) (ZMod 2) {x | P x}).toAddSubgroup

/-- A chain vanishes outside the generators satisfying `P`. -/
theorem mem_spanGroup {P : κ → Prop} {v : κ →₀ ZMod 2} :
    v ∈ spanGroup P ↔ ∀ x, v x ≠ 0 → P x := by
  simp [spanGroup, Finsupp.mem_supported, Set.subset_def]

/-- A linear map that carries the generators satisfying `P` into chains on generators satisfying
`Q` carries the one span into the other. -/
theorem map_mem_spanGroup (T : (κ →₀ ZMod 2) →ₗ[ZMod 2] (γ →₀ ZMod 2)) {P : κ → Prop}
    {Q : γ → Prop} (hT : ∀ x, P x → ∀ y, T (Finsupp.single x 1) y ≠ 0 → Q y) {v : κ →₀ ZMod 2}
    (hv : v ∈ spanGroup P) : T v ∈ spanGroup Q :=
  map_mem_of_forall_single T (W := Finsupp.supported (ZMod 2) (ZMod 2) {y | Q y})
    (fun x hx => (Finsupp.mem_supported _ _).2 fun y hy =>
      hT x hx y (Finsupp.mem_support_iff.1 hy)) hv

/-- Renaming generators carries the span of those satisfying `P` into that of those satisfying
`Q` if it carries the former generators to the latter. -/
theorem lmapDomain_mem_spanGroup (φ : κ → γ) {P : κ → Prop} {Q : γ → Prop}
    (h : ∀ x, P x → Q (φ x)) {v : κ →₀ ZMod 2} (hv : v ∈ spanGroup P) :
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) φ v ∈ spanGroup Q := by
  refine map_mem_spanGroup _ (fun x hx y hy => ?_) hv
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hy
  rw [show y = φ x from not_not.1 fun h' => hy (Finsupp.single_eq_of_ne h')]
  exact h x hx

/-- `IsLevelQuasiIso.comp` for linear maps: the composite of two level quasi-isomorphisms is
one. -/
theorem IsLevelQuasiIso.compₗ {A B C : Type*} [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B]
    [Module (ZMod 2) B] [AddCommGroup C] [Module (ZMod 2) C] {gA LA : ℤ → AddSubgroup A}
    {dA : A →+ A} {gB LB : ℤ → AddSubgroup B} {dB : B →+ B} {gC LC : ℤ → AddSubgroup C}
    {dC : C →+ C} {φ : A →ₗ[ZMod 2] B} {ψ : B →ₗ[ZMod 2] C}
    (hψ : IsLevelQuasiIso gB LB dB gC LC dC ψ.toAddMonoidHom)
    (hφ : IsLevelQuasiIso gA LA dA gB LB dB φ.toAddMonoidHom) :
    IsLevelQuasiIso gA LA dA gC LC dC (ψ ∘ₗ φ).toAddMonoidHom :=
  hψ.comp hφ

/-- The differential of a sum of copies of a complex on generators. -/
noncomputable def copiesDifferential (β : Type*) (D : (κ →₀ ZMod 2) →ₗ[ZMod 2] (κ →₀ ZMod 2)) :
    (κ × β →₀ ZMod 2) →ₗ[ZMod 2] (κ × β →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun p =>
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun x => (x, p.2)) (D (Finsupp.single p.1 1))

/-- The differential of the copies on a chain of one copy. -/
theorem copiesDifferential_lmapDomain (D : (κ →₀ ZMod 2) →ₗ[ZMod 2] (κ →₀ ZMod 2)) (b : β)
    (v : κ →₀ ZMod 2) :
    copiesDifferential β D (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun x => (x, b)) v) =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun x => (x, b)) (D v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single x c =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, copiesDifferential,
      Finsupp.linearCombination_single, one_smul]

/-- A linear map that commutes with endomorphisms and is bijective from the pieces onto the pieces
is bijective on the homology of every level and degree. -/
theorem IsLevelQuasiIso.of_bijective_pieces {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {gA LA : ℤ → AddSubgroup A} {dA : A →+ A} {gB LB : ℤ → AddSubgroup B} {dB : B →+ B}
    (φ : A →+ B) (hg : ∀ e, ∀ a ∈ gA e, φ a ∈ gB e) (hl : ∀ s, ∀ a ∈ LA s, φ a ∈ LB s)
    (hd : ∀ a, φ (dA a) = dB (φ a)) (hdg : ∀ e, ∀ a ∈ gA e, dA a ∈ gA (e - 1))
    (hinj : ∀ e, ∀ a ∈ gA e, φ a = 0 → a = 0)
    (hsurj : ∀ e s b, b ∈ gB e → b ∈ LB s → ∃ a, a ∈ gA e ∧ a ∈ LA s ∧ φ a = b) :
    IsLevelQuasiIso gA LA dA gB LB dB φ where
  map_grade := hg
  map_level := hl
  map_d := hd
  injective s e a ha hae _ := by
    rintro ⟨b, hb, hbe, hdb⟩
    obtain ⟨a', hae', ha', rfl⟩ := hsurj _ _ b hbe hb
    refine ⟨a', ha', hae', sub_eq_zero.1 (hinj e _ (sub_mem ?_ hae) ?_)⟩
    · simpa using hdg _ a' hae'
    · rw [map_sub, hd, hdb, sub_self]
  surjective s e b hb hbe hdb := by
    obtain ⟨a, hae, ha, rfl⟩ := hsurj _ _ b hbe hb
    have h0 : dA a = 0 := hinj _ _ (hdg e a hae) (by rw [hd, hdb])
    exact ⟨a, ha, hae, h0, 0, zero_mem _, zero_mem _, by simp⟩

/-- A differential that lowers the degree of every generator by one carries the span of the
generators of degree `e` into that of the generators of degree `e - 1`. -/
theorem differential_mem_spanGroup {deg lev : κ → ℤ}
    {D : (κ →₀ ZMod 2) →ₗ[ZMod 2] (κ →₀ ZMod 2)}
    (hDd : ∀ x, D (Finsupp.single x 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {y | deg y = deg x - 1 ∧ lev y ≤ lev x}) :
    ∀ e, ∀ v ∈ spanGroup (fun x => deg x = e), D v ∈ spanGroup fun x => deg x = e - 1 :=
  fun e v hv => map_mem_spanGroup D (fun x hx y hy => by
    rw [((Finsupp.mem_supported _ _).1 (hDd x) (Finsupp.mem_support_iff.2 hy)).1, hx]) hv

/-- Renaming the generators is bijective on the homology of every level and degree. -/
theorem isLevelQuasiIso_domLCongr (σ : κ ≃ γ) {deg lev : κ → ℤ} {deg' lev' : γ → ℤ}
    (hdeg : ∀ x, deg' (σ x) = deg x) (hlev : ∀ x, lev' (σ x) = lev x)
    {D : (κ →₀ ZMod 2) →ₗ[ZMod 2] (κ →₀ ZMod 2)} {D' : (γ →₀ ZMod 2) →ₗ[ZMod 2] (γ →₀ ZMod 2)}
    (hD : ∀ x, Finsupp.mapDomain σ (D (Finsupp.single x 1)) = D' (Finsupp.single (σ x) 1))
    (hDd : ∀ x, D (Finsupp.single x 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {y | deg y = deg x - 1 ∧ lev y ≤ lev x}) :
    IsLevelQuasiIso (fun e => spanGroup fun x => deg x = e) (fun s => spanGroup fun x => lev x ≤ s)
      D.toAddMonoidHom (fun e => spanGroup fun x => deg' x = e)
      (fun s => spanGroup fun x => lev' x ≤ s) D'.toAddMonoidHom
      (Finsupp.lmapDomain (ZMod 2) (ZMod 2) σ).toAddMonoidHom := by
  refine IsLevelQuasiIso.of_bijective_pieces _
    (fun e v hv => lmapDomain_mem_spanGroup σ (fun x hx => (hdeg x).trans hx) hv)
    (fun s v hv => lmapDomain_mem_spanGroup σ (fun x hx => (hlev x).trans_le hx) hv) (fun v => ?_)
    (differential_mem_spanGroup hDd)
    (fun e v _ h => Finsupp.mapDomain_injective σ.injective
      (h.trans Finsupp.mapDomain_zero.symm))
    (fun e s w hwe hws => ⟨Finsupp.lmapDomain (ZMod 2) (ZMod 2) σ.symm w,
      lmapDomain_mem_spanGroup σ.symm (fun y hy => ?_) hwe,
      lmapDomain_mem_spanGroup σ.symm (fun y hy => ?_) hws, ?_⟩)
  · induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | single x c =>
      rw [← Finsupp.smul_single_one]
      simp only [LinearMap.toAddMonoidHom_coe, map_smul, Finsupp.lmapDomain_apply, hD,
        Finsupp.mapDomain_single]
  · rw [← hdeg, σ.apply_symm_apply, hy]
  · rw [← hlev, σ.apply_symm_apply]
    exact hy
  · simp [← Finsupp.mapDomain_comp]

/-- The copy `b` of a chain on two copies of the generators. -/
noncomputable abbrev copyOf (b : Bool) : (κ × Bool →₀ ZMod 2) →ₗ[ZMod 2] (κ →₀ ZMod 2) :=
  Finsupp.lcomapDomain (fun x => (x, b)) (Prod.mk_left_injective b)

/-- A chain on one copy is its own copy and has nothing in the other. -/
theorem copyOf_lmapDomain (b b' : Bool) (u : κ →₀ ZMod 2) :
    copyOf b (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun x => (x, b')) u) =
      if b' = b then u else 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]; split_ifs <;> simp
  | single x c =>
    ext y
    split_ifs with h <;> simp [copyOf, Finsupp.lcomapDomain, h]

/-- A chain is the sum of its two copies. -/
theorem lmapDomain_copyOf (v : κ × Bool →₀ ZMod 2) :
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun x => (x, false)) (copyOf false v) +
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun x => (x, true)) (copyOf true v) = v := by
  ext ⟨x, b⟩
  cases b <;> simp only [Finsupp.add_apply, Finsupp.lmapDomain_apply]
  · rw [Finsupp.mapDomain_apply (Prod.mk_left_injective false) _ x,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
    rfl
  · rw [Finsupp.mapDomain_apply (Prod.mk_left_injective true) _ x,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]
    rfl

/-- Two copies of a complex, the second shifted by `(-1, -1)`, are the sum of the complex and
its shift. -/
theorem isLevelQuasiIso_split {deg lev : κ → ℤ} {D : (κ →₀ ZMod 2) →ₗ[ZMod 2] (κ →₀ ZMod 2)}
    (hDd : ∀ x, D (Finsupp.single x 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {y | deg y = deg x - 1 ∧ lev y ≤ lev x}) :
    IsLevelQuasiIso (fun e => spanGroup fun p : κ × Bool => deg p.1 - p.2.toNat = e)
      (fun s => spanGroup fun p : κ × Bool => lev p.1 - p.2.toNat ≤ s)
      (copiesDifferential Bool D).toAddMonoidHom
      (fun e => (spanGroup fun x => deg x = e).prod (spanGroup fun x => deg x = e + 1))
      (fun s => (spanGroup fun x => lev x ≤ s).prod (spanGroup fun x => lev x ≤ s + 1))
      (D.prodMap D).toAddMonoidHom ((copyOf false).prod (copyOf true)).toAddMonoidHom := by
  have hcopy : ∀ {P : κ × Bool → Prop} {Q : κ → Prop} (b : Bool), (∀ x, P (x, b) → Q x) →
      ∀ v ∈ spanGroup P, copyOf b v ∈ spanGroup Q := by
    intro P Q b h v hv
    exact mem_spanGroup.2 fun x hx => h x (mem_spanGroup.1 hv (x, b) hx)
  have hd : ∀ (b : Bool) v, copyOf b (copiesDifferential Bool D v) = D (copyOf b v) := by
    intro b v
    conv_lhs => rw [← lmapDomain_copyOf v]
    simp only [map_add, copiesDifferential_lmapDomain, copyOf_lmapDomain]
    cases b <;> simp
  refine IsLevelQuasiIso.of_bijective_pieces _
    (fun e v hv => ⟨hcopy _ (fun x hx => by simpa using hx) v hv,
      hcopy _ (fun x hx => by simp at hx; omega) v hv⟩)
    (fun s v hv => ⟨hcopy _ (fun x hx => by simpa using hx) v hv,
      hcopy _ (fun x hx => by simp at hx; omega) v hv⟩)
    (fun v => Prod.ext (hd _ v) (hd _ v)) (fun e v hv => ?_)
    (fun e v _ h => ?_) (fun e s w hwe hws => ⟨_, add_mem
      (lmapDomain_mem_spanGroup (fun x => (x, false)) (fun x hx => by simpa using hx) hwe.1)
      (lmapDomain_mem_spanGroup (fun x => (x, true)) (fun x hx => by simp; omega) hwe.2), add_mem
      (lmapDomain_mem_spanGroup (fun x => (x, false)) (fun x hx => by simpa using hx) hws.1)
      (lmapDomain_mem_spanGroup (fun x => (x, true)) (fun x hx => by simp; omega) hws.2), ?_⟩)
  · rw [LinearMap.toAddMonoidHom_coe, ← lmapDomain_copyOf v, map_add, copiesDifferential_lmapDomain,
      copiesDifferential_lmapDomain]
    refine add_mem (lmapDomain_mem_spanGroup _ (fun x hx => ?_)
      (differential_mem_spanGroup hDd e _ (hcopy _ (fun x hx => by simpa using hx) v hv)))
      (lmapDomain_mem_spanGroup _ (fun x hx => ?_)
      (differential_mem_spanGroup hDd (e + 1) _ (hcopy _ (fun x hx => by simp at hx; omega) v hv)))
    · simpa using hx
    · simp; omega
  · rw [← lmapDomain_copyOf v, show copyOf false v = 0 from congrArg Prod.fst h,
      show copyOf true v = 0 from congrArg Prod.snd h, map_zero, map_zero, add_zero]
  · simp only [LinearMap.toAddMonoidHom_coe, LinearMap.prod_apply, Function.prod_apply, map_add,
      copyOf_lmapDomain]
    simp

end Generators

variable {n : ℕ} (G : Diagram n)

/-- The differential of `C⁻(G)` with the variables of `Z` set to zero, on monomial generators. -/
noncomputable abbrev blockedOp (Z : Finset (Fin n)) : Gens n →ₗ[ZMod 2] Gens n :=
  killVars Z ∘ₗ G.rectOp (ZMod 2) (fun _ => 1) ∅

/-- A chain map from a complex on generators, bijective on the homology of every level and degree,
to the complex with the variables of `Z` set to zero. -/
abbrev IsBlockedModel {κ : Type*} (Z : Finset (Fin n)) (deg lev : κ → ℤ)
    (D : (κ →₀ ZMod 2) →ₗ[ZMod 2] (κ →₀ ZMod 2)) (f : (κ →₀ ZMod 2) →ₗ[ZMod 2] Gens n) : Prop :=
  IsLevelQuasiIso (fun e => spanGroup fun x => deg x = e) (fun s => spanGroup fun x => lev x ≤ s)
    D.toAddMonoidHom (fun e => (varGrade (hatDegree G) Z e).toAddSubgroup)
    (fun s => (varLevel (hatLevel G) Z s).toAddSubgroup) (blockedOp G Z).toAddMonoidHom
    f.toAddMonoidHom

/-- The variables of two columns of a knot are homotopic by a map of bidegree `(-1, -1)`. -/
theorem exists_variableHomotopy (hG : ∀ i j, G.comp i = G.comp j) (i j : Fin n) :
    ∃ H : Gens n →ₗ[ZMod 2] Gens n,
      (∀ l, mulVar (ZMod 2) (Equiv.Perm (Fin n)) l ∘ₗ H =
        H ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) l) ∧
      (∀ c, G.rectOp (ZMod 2) (fun _ => 1) ∅ (H c) + H (G.rectOp (ZMod 2) (fun _ => 1) ∅ c) =
        mulVar (ZMod 2) (Equiv.Perm (Fin n)) j c + mulVar (ZMod 2) (Equiv.Perm (Fin n)) i c) ∧
      ∀ p q, H (Finsupp.single p 1) q ≠ 0 →
        hatDegree G q = hatDegree G p - 1 ∧ hatLevel G q ≤ hatLevel G p - 1 := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB n => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  obtain ⟨t, ht⟩ := (G.comp_eq_comp_iff.1 (hG j i)).exists_nat_pow_eq
  refine ⟨∑ s ∈ Finset.range t, G.rectOpThrough (ZMod 2) (fun _ => 1) ((G.next ^ (s + 1)) j),
    fun l => LinearMap.ext fun v => ?_, fun c => ?_, fun p q h => ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun s _ =>
      LinearMap.congr_fun (G.mulVar_comp_rectOpThrough (fun _ => 1) _ l) v
  · have h := LinearMap.congr_fun (G.rectOp_comp_sum_rectOpThrough_add hS j t) c
    rw [ht, LinearMap.sub_apply, ZModModule.sub_eq_add] at h
    exact h
  · rw [LinearMap.sum_apply, Finsupp.finsetSum_apply] at h
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨x, m⟩ := p
    rw [rectOpThrough_single, Finsupp.finsetSum_apply] at hs
    obtain ⟨r, hr, hrq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    have hx : r.src = x := (Finset.mem_filter.1 hr).2
    subst hx
    split_ifs at hrq with hc
    swap
    · exact absurd rfl hrq
    obtain rfl : (r.tgt, m + G.chainExponent r.rect.chain) = q :=
      not_not.1 fun h' => hrq (Finsupp.single_eq_of_ne (Ne.symm h'))
    obtain ⟨e1, e2⟩ := hatDegree_hatLevel_tgt (G := G) r m (G.chainExponent r.rect.chain) 0
      (by simp only [coe_chainExponent_chain, sub_zero])
    have hX : r.rect.chain ((G.next ^ (s + 1)) j, G.X ((G.next ^ (s + 1)) j)) ≤
        ∑ i, r.rect.chain (i, G.X i) :=
      Finset.single_le_sum (f := fun i => r.rect.chain (i, G.X i))
        (fun i _ => r.rect.chain_nonneg _) (Finset.mem_univ _)
    omega

/-- **One more variable of a model.**  Two copies of a model of the complex with the variables of
`Z` zero, the second shifted by `(-1, -1)`, model that with `U_j` zero as well. -/
theorem exists_isBlockedModel_insert (hG : ∀ i j, G.comp i = G.comp j) {κ : Type*}
    {deg lev : κ → ℤ} {D : (κ →₀ ZMod 2) →ₗ[ZMod 2] (κ →₀ ZMod 2)}
    (hD : ∀ x, D (Finsupp.single x 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {y | deg y = deg x - 1 ∧ lev y ≤ lev x})
    {Z : Finset (Fin n)} {i j : Fin n} (hi : i ∈ Z) (hj : j ∉ Z)
    {f : (κ →₀ ZMod 2) →ₗ[ZMod 2] Gens n} (hf : IsBlockedModel G Z deg lev D f) :
    ∃ f', IsBlockedModel G (insert j Z) (fun p : κ × Bool => deg p.1 - p.2.toNat)
      (fun p => lev p.1 - p.2.toNat) (copiesDifferential Bool D) f' := by
  obtain ⟨H, hHU, hH, hHp⟩ := exists_variableHomotopy G hG i j
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB n => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  have key := isLevelQuasiIso_killVar (deg := hatDegree G) (lev := hatLevel G)
    (fun p l => (hatDegree_hatLevel_add_single (G := G) p l).1)
    (fun p l => (hatDegree_hatLevel_add_single (G := G) p l).2)
    (mulVar_comp_rectOp G) hHU
    (fun c => LinearMap.congr_fun (G.rectOp_comp_rectOp_of_isSignFunction hS) c)
    (fun p q h => hatDegree_hatLevel_of_rectOp_ne_zero h) hHp hi hj hH
  have h1 := IsLevelQuasiIso.prodShift hf
  have h2 := isLevelQuasiIso_split hD
  have h3 := IsLevelQuasiIso.compₗ h1 h2
  have h4 := IsLevelQuasiIso.compₗ key h3
  exact ⟨_, h4⟩

/-- The copies of a complex keep its bidegrees when the copy `b` is shifted down by `a b` in
both. -/
theorem copiesDifferential_single_mem_supported {κ β : Type*} {deg lev : κ → ℤ}
    {D : (κ →₀ ZMod 2) →ₗ[ZMod 2] (κ →₀ ZMod 2)}
    (hD : ∀ x, D (Finsupp.single x 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {y | deg y = deg x - 1 ∧ lev y ≤ lev x})
    (a : β → ℤ) (p : κ × β) :
    copiesDifferential β D (Finsupp.single p 1) ∈ Finsupp.supported (ZMod 2) (ZMod 2)
      {q | deg q.1 - a q.2 = deg p.1 - a p.2 - 1 ∧ lev q.1 - a q.2 ≤ lev p.1 - a p.2} := by
  rw [copiesDifferential, Finsupp.linearCombination_single, one_smul]
  refine (Finsupp.lmapDomain_supported _ _ _ _).le ⟨_, hD p.1, rfl⟩ |> Finsupp.supported_mono ?_
  rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
  exact ⟨by simp only; omega, by simp only; omega⟩

/-- The coordinates of `Ĉ(G)` as chains on the monomial generators. -/
noncomputable def hatToGens (i : Fin n) :
    ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸ IsHatTau.varMultiples n i)
      →ₗ[ZMod 2] Gens n :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) Subtype.val ∘ₗ (hatBasis i).repr.toLinearMap

/-- The coordinates vanish only at zero. -/
theorem hatToGens_injective (i : Fin n) : Function.Injective (hatToGens i) :=
  (Finsupp.mapDomain_injective Subtype.val_injective).comp (hatBasis i).repr.injective

/-- The coordinates of the class of `v` are `v` with the variable of column `i` set to zero. -/
theorem hatToGens_mkQ (i : Fin n) (v : Gens n) :
    hatToGens i ((IsHatTau.varMultiples n i).mkQ (monomialEquiv n (ZMod 2) v)) =
      killVars {i} v := by
  classical
  ext p
  simp only [hatToGens, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply,
    killVars_apply, Finset.mem_singleton, forall_eq]
  split_ifs with hp
  · rw [show p = Subtype.val (⟨p, hp⟩ : HatIndex i) from rfl,
      Finsupp.mapDomain_apply Subtype.val_injective, hatBasis_repr_mkQ, coeff_monomialEquiv]
    rfl
  · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => hp (hq ▸ q.2)

/-- The coordinates carry spans of basis vectors to spans of generators. -/
theorem hatToGens_mem_iff (i : Fin n) (P : Equiv.Perm (Fin n) × (Fin n → ℕ) → Prop)
    (q : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸ IsHatTau.varMultiples n i) :
    hatToGens i q ∈ varSupported {i} P ↔
      q ∈ Submodule.span (ZMod 2) (hatBasis i '' {p | P p.1}) := by
  rw [Module.Basis.mem_span_image, mem_varSupported, Set.subset_def]
  simp only [hatToGens, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply]
  constructor
  · intro h p hp
    refine (h p.1 ?_).2
    rw [Finsupp.mapDomain_apply Subtype.val_injective]
    exact Finsupp.mem_support_iff.1 hp
  · intro h p hp
    obtain ⟨p, rfl⟩ : p ∈ Set.range (Subtype.val : HatIndex i → _) := by
      by_contra h'
      exact hp (Finsupp.mapDomain_of_notMem_range _ _ h')
    rw [Finsupp.mapDomain_apply Subtype.val_injective] at hp
    exact ⟨fun l hl => Finset.mem_singleton.1 hl ▸ p.2,
      h p (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hp))⟩

/-- The coordinates commute with the differentials. -/
theorem hatToGens_differential (i : Fin n)
    (q : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸ IsHatTau.varMultiples n i) :
    hatToGens i (IsHatTau.differential G i q) = blockedOp G {i} (hatToGens i q) := by
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨v, rfl⟩ := (monomialEquiv n (ZMod 2)).surjective c
  rw [differential_mkQ, ← monomialEquiv_rectOp, hatToGens_mkQ, hatToGens_mkQ, LinearMap.comp_apply]
  exact (killVars_comp_killVars _ (mulVar_comp_rectOp G) _ _).symm

/-- The coordinates are bijective on the homology of every level and degree. -/
theorem isLevelQuasiIso_hatToGens (hG : ∀ i j, G.comp i = G.comp j) (i : Fin n) :
    IsLevelQuasiIso (fun e => (hatGrading G i e).toAddSubgroup)
      (fun s => (hatFiltration G i s).toAddSubgroup)
      (IsHatTau.differential G i).toAddMonoidHom
      (fun e => (varGrade (hatDegree G) {i} e).toAddSubgroup)
      (fun s => (varLevel (hatLevel G) {i} s).toAddSubgroup) (blockedOp G {i}).toAddMonoidHom
      (hatToGens i).toAddMonoidHom where
  map_grade e q hq := (hatToGens_mem_iff i _ q).2 (hatGrading_eq_span G i e ▸ hq)
  map_level s q hq := (hatToGens_mem_iff i _ q).2 (level_eq_span_hatBasis G i hG s ▸ hq)
  map_d q := hatToGens_differential G i q
  injective s e q hq hqe hdq := by
    rintro ⟨b, hb, hbe, hdb⟩
    obtain ⟨c, rfl⟩ : ∃ c, hatToGens i c = b :=
      ⟨_, (hatToGens_mkQ i b).trans (killVars_of_mem hbe)⟩
    rw [Submodule.mem_toAddSubgroup] at hb hbe
    rw [hatToGens_mem_iff] at hb hbe
    refine ⟨c, ?_, ?_, hatToGens_injective i ((hatToGens_differential G i c).trans hdb)⟩
    · rw [Submodule.mem_toAddSubgroup, level_eq_span_hatBasis G i hG]
      exact hb
    · rw [Submodule.mem_toAddSubgroup, hatGrading_eq_span]
      exact hbe
  surjective s e v hv hve hdv := by
    obtain ⟨c, rfl⟩ : ∃ c, hatToGens i c = v :=
      ⟨_, (hatToGens_mkQ i v).trans (killVars_of_mem hve)⟩
    rw [Submodule.mem_toAddSubgroup] at hv hve
    rw [hatToGens_mem_iff] at hv hve
    have h0 : IsHatTau.differential G i c = 0 := hatToGens_injective i
      ((hatToGens_differential G i c).trans (hdv.trans (map_zero (hatToGens i)).symm))
    refine ⟨c, ?_, ?_, h0, 0, zero_mem _, zero_mem _, by simp⟩
    · rw [Submodule.mem_toAddSubgroup, level_eq_span_hatBasis G i hG]
      exact hv
    · rw [Submodule.mem_toAddSubgroup, hatGrading_eq_span]
      exact hve

/-- A model of `Ĉ(G)` gives one of the complex in which only the variable of column `i` is
zero. -/
theorem exists_isBlockedModel_singleton (hG : ∀ i j, G.comp i = G.comp j) (i : Fin n) {κ : Type*}
    {deg lev : κ → ℤ} {D : (κ →₀ ZMod 2) →ₗ[ZMod 2] (κ →₀ ZMod 2)}
    (f : (κ →₀ ZMod 2) →ₗ[ZMod 2]
      ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸ IsHatTau.varMultiples n i))
    (hf : IsLevelQuasiIso (fun e => spanGroup fun x => deg x = e)
      (fun s => spanGroup fun x => lev x ≤ s) D.toAddMonoidHom
      (fun e => (hatGrading G i e).toAddSubgroup)
      (fun s => (hatFiltration G i s).toAddSubgroup)
      (IsHatTau.differential G i).toAddMonoidHom f.toAddMonoidHom) :
    ∃ f', IsBlockedModel G {i} deg lev D f' :=
  ⟨hatToGens i ∘ₗ f, IsLevelQuasiIso.compₗ (isLevelQuasiIso_hatToGens G hG i) hf⟩

/-- A model of the complex with one variable zero gives a model, on `2 ^ |T|` copies, of that
with the variables of `T` zero as well. -/
theorem exists_isBlockedModel_copies (hG : ∀ i j, G.comp i = G.comp j) {κ : Type*}
    {deg lev : κ → ℤ} {D : (κ →₀ ZMod 2) →ₗ[ZMod 2] (κ →₀ ZMod 2)}
    (hD : ∀ x, D (Finsupp.single x 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {y | deg y = deg x - 1 ∧ lev y ≤ lev x})
    {i : Fin n} {T : Finset (Fin n)} (hi : i ∉ T) {f₀ : (κ →₀ ZMod 2) →ₗ[ZMod 2] Gens n}
    (hf₀ : IsBlockedModel G {i} deg lev D f₀) (k : ℕ) (hk : T.card = k) :
    ∃ g, IsBlockedModel G (insert i T) (fun p : κ × (Fin k → Bool) =>
        deg p.1 - ∑ t, ((p.2 t).toNat : ℤ)) (fun p => lev p.1 - ∑ t, ((p.2 t).toNat : ℤ))
      (copiesDifferential (Fin k → Bool) D) g := by
  induction T using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := by simpa using hk.symm
    rw [insert_empty_eq]
    have h2 := isLevelQuasiIso_domLCongr (Equiv.prodUnique κ (Fin 0 → Bool))
      (deg := fun p : κ × (Fin 0 → Bool) => deg p.1 - ∑ t, ((p.2 t).toNat : ℤ))
      (lev := fun p : κ × (Fin 0 → Bool) => lev p.1 - ∑ t, ((p.2 t).toNat : ℤ))
      (deg' := deg) (lev' := lev) (D := copiesDifferential (Fin 0 → Bool) D) (D' := D)
      (fun p => by simp) (fun p => by simp) (fun p => ?_)
      (copiesDifferential_single_mem_supported (β := Fin 0 → Bool) hD
        fun b => ∑ t, ((b t).toNat : ℤ))
    · exact ⟨_, IsLevelQuasiIso.compₗ hf₀ h2⟩
    · obtain ⟨x, b⟩ := p
      rw [copiesDifferential, Finsupp.linearCombination_single, one_smul,
        Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
      exact Finsupp.mapDomain_id
  | insert j T hjT ih =>
    rw [Finset.mem_insert, not_or] at hi
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 :=
      ⟨T.card, by rw [← hk, Finset.card_insert_of_notMem hjT]⟩
    rw [Finset.card_insert_of_notMem hjT, Nat.succ_inj] at hk
    obtain ⟨g, hg⟩ := ih hi.2 k hk
    obtain ⟨g', hg'⟩ := exists_isBlockedModel_insert G hG
      (copiesDifferential_single_mem_supported (β := Fin k → Bool) hD
        fun b => ∑ t, ((b t).toNat : ℤ))
      (Finset.mem_insert_self i T) (j := j) (by simp [Ne.symm hi.1, hjT]) hg
    rw [Finset.insert_comm]
    have h2 := isLevelQuasiIso_domLCongr
      (((Equiv.refl κ).prodCongr (Fin.consEquiv fun _ => Bool).symm).trans
        (((Equiv.refl κ).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
      (deg := fun p : κ × (Fin (k + 1) → Bool) => deg p.1 - ∑ t, ((p.2 t).toNat : ℤ))
      (lev := fun p : κ × (Fin (k + 1) → Bool) => lev p.1 - ∑ t, ((p.2 t).toNat : ℤ))
      (deg' := fun p : (κ × (Fin k → Bool)) × Bool =>
        (deg p.1.1 - ∑ t, ((p.1.2 t).toNat : ℤ)) - p.2.toNat)
      (lev' := fun p : (κ × (Fin k → Bool)) × Bool =>
        (lev p.1.1 - ∑ t, ((p.1.2 t).toNat : ℤ)) - p.2.toNat)
      (D := copiesDifferential (Fin (k + 1) → Bool) D)
      (D' := copiesDifferential Bool (copiesDifferential (Fin k → Bool) D))
      (fun p => ?_) (fun p => ?_) (fun p => ?_)
      (copiesDifferential_single_mem_supported (β := Fin (k + 1) → Bool) hD
        fun b => ∑ t, ((b t).toNat : ℤ))
    · exact ⟨_, IsLevelQuasiIso.compₗ hg' h2⟩
    · simp [Fin.sum_univ_succ, Fin.tail]
      ring
    · simp [Fin.sum_univ_succ, Fin.tail]
      ring
    · obtain ⟨x, b⟩ := p
      simp only [copiesDifferential, Finsupp.linearCombination_single, one_smul,
        Finsupp.lmapDomain_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.refl_apply, ← Finsupp.mapDomain_comp]
      rfl

/-- **The tilde complex from a model of the hat complex.**  From a chain map of a complex on
generators to `Ĉ(G)`, bijective on the homology of every level and degree, one gets such a map
from its `2 ^ (n - 1)` copies, shifted down by the number of `true`s, to the tilde complex. -/
theorem exists_isLevelQuasiIso_tilde (hG : ∀ i j, G.comp i = G.comp j) (i : Fin n) {κ : Type*}
    {deg lev : κ → ℤ} {D : (κ →₀ ZMod 2) →ₗ[ZMod 2] (κ →₀ ZMod 2)}
    (hD : ∀ x, D (Finsupp.single x 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {y | deg y = deg x - 1 ∧ lev y ≤ lev x})
    (f : (κ →₀ ZMod 2) →ₗ[ZMod 2]
      ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸ IsHatTau.varMultiples n i))
    (hf : IsLevelQuasiIso (fun e => spanGroup fun x => deg x = e)
      (fun s => spanGroup fun x => lev x ≤ s) D.toAddMonoidHom
      (fun e => (hatGrading G i e).toAddSubgroup)
      (fun s => (hatFiltration G i s).toAddSubgroup)
      (IsHatTau.differential G i).toAddMonoidHom f.toAddMonoidHom)
    (k : ℕ) (hk : n = k + 1) :
    ∃ g : (κ × (Fin k → Bool) →₀ ZMod 2) →ₗ[ZMod 2] (Equiv.Perm (Fin n) →₀ ZMod 2),
      IsLevelQuasiIso (fun e => spanGroup fun p => deg p.1 - ∑ t, ((p.2 t).toNat : ℤ) = e)
        (fun s => spanGroup fun p => lev p.1 - ∑ t, ((p.2 t).toNat : ℤ) ≤ s)
        (copiesDifferential (Fin k → Bool) D).toAddMonoidHom
        (fun e => spanGroup fun x => G.maslov x = e)
        (fun s => spanGroup fun x => G.totalAlexander x ≤ s)
        (tildeDifferential G).toAddMonoidHom g.toAddMonoidHom := by
  classical
  obtain ⟨f₀, hf₀⟩ := exists_isBlockedModel_singleton G hG i f hf
  obtain ⟨g, hg⟩ := exists_isBlockedModel_copies G hG hD (Finset.notMem_erase i Finset.univ) hf₀ k
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, hk]
        rfl)
  rw [Finset.insert_erase (Finset.mem_univ i)] at hg
  -- with all variables zero the generators are the states
  let ψ : Gens n →ₗ[ZMod 2] (Equiv.Perm (Fin n) →₀ ZMod 2) :=
    Finsupp.lcomapDomain (fun x => (x, 0)) (Prod.mk_left_injective (0 : Fin n → ℕ))
  have hψ : ∀ v, setVarsZero n (monomialEquiv n (ZMod 2) v) = ψ v := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single p c =>
      obtain ⟨x, m⟩ := p
      rw [monomialEquiv_single, setVarsZero_single_monomial]
      ext y
      simp only [ψ, Finsupp.lcomapDomain, LinearMap.coe_mk, AddHom.coe_mk,
        Finsupp.comapDomain_apply, Finsupp.single_apply, Prod.mk.injEq]
      by_cases hm : m = 0
      · subst hm
        have : (Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ)) = 0 := Finsupp.ext fun _ => rfl
        simp [this, Finsupp.single_apply]
      · rw [if_neg fun h => hm (funext fun t => DFunLike.congr_fun h t)]
        simp [hm]
  have hψk : ∀ v, ψ (killVars Finset.univ v) = ψ v := fun v => by
    ext y
    simp [ψ, Finsupp.lcomapDomain, killVars_apply]
  have hzero : ∀ {p : Equiv.Perm (Fin n) × (Fin n → ℕ)}, (∀ t ∈ Finset.univ, p.2 t = 0) →
      p = (p.1, 0) := fun h => Prod.ext rfl (funext fun t => h t (Finset.mem_univ t))
  have hmem : ∀ (P : Equiv.Perm (Fin n) × (Fin n → ℕ) → Prop) (R : Equiv.Perm (Fin n) → Prop),
      (∀ x, P (x, 0) ↔ R x) → ∀ v ∈ varSupported Finset.univ P, ψ v ∈ spanGroup R := by
    intro P R h v hv
    rw [Submodule.mem_toAddSubgroup, Finsupp.mem_supported']
    intro x hx
    by_contra h'
    exact hx ((h x).1 (mem_varSupported.1 hv (x, 0) h').2)
  have hlift : ∀ (P : Equiv.Perm (Fin n) × (Fin n → ℕ) → Prop) (R : Equiv.Perm (Fin n) → Prop),
      (∀ x, P (x, 0) ↔ R x) → ∀ w ∈ spanGroup R,
        Finsupp.mapDomain (fun x => (x, 0)) w ∈ varSupported Finset.univ P := by
    intro P R h w hw
    refine (Finsupp.lmapDomain_supported _ _ _ _).le ⟨_, hw, rfl⟩ |> Finsupp.supported_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun _ _ => rfl, (h x).2 hx⟩
  have hdeg : ∀ x, hatDegree G (x, 0) = G.maslov x := fun x => by simp [hatDegree]
  have hlev : ∀ x, hatLevel G (x, 0) = G.totalAlexander x := fun x => by simp [hatLevel]
  refine ⟨ψ ∘ₗ g, IsLevelQuasiIso.compₗ (IsLevelQuasiIso.of_bijective_pieces _
    (fun e v hv => hmem _ _ (fun x => by rw [hdeg]) v hv)
    (fun s v hv => hmem _ _ (fun x => by rw [hlev]) v hv) (fun v => ?_)
    (fun e v hv => killVars_map_mem
      (fun p q hp h => (hatDegree_hatLevel_of_rectOp_ne_zero h).1.trans (by rw [hp])) _ hv)
    (fun e v hv h => ?_) (fun e s w hwe hws => ?_)) hg⟩
  · simp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply]
    rw [hψk, ← hψ, monomialEquiv_rectOp, setVarsZero_differential, hψ]
  · ext p
    by_contra h'
    have hp := hzero (mem_varSupported.1 hv p h').1
    rw [hp] at h'
    exact h' (DFunLike.congr_fun h p.1)
  · refine ⟨Finsupp.mapDomain (fun x => (x, 0)) w, hlift _ _ (fun x => by rw [hdeg]) w hwe,
      hlift _ _ (fun x => by rw [hlev]) w hws, ?_⟩
    exact Finsupp.comapDomain_mapDomain _ (Prod.mk_left_injective _) w

end GridConcordance
