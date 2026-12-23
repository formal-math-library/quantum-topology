/-
Resolutions of graded right modules cut at a finite degree.
-/
import Canon.GradedModule.RightByGroup
import Canon.Lemmas.FloerLinks.Webster.TorAcyclic

/-!
# Resolutions cut at a finite degree

A resolution of a graded right module that is cut at a degree `t` has projective terms below `t`
and any last term. A map of the resolved modules lifts, keeping degrees if it keeps them, and all
its lifts agree on the cycles in degree `t` after tensoring with a left module. So what these
cycles are does not depend on the resolution, with every endomorphism that lifts.

## Main definitions

* `FloerLinks.Webster.RightCutResolution`: a cut resolution.
* `FloerLinks.Webster.RightCutResolution.cycles`: the cycles after tensoring.
* `FloerLinks.Webster.RightCutResolution.IsLift`: a lift of a map.

## Main results

* `FloerLinks.Webster.RightCutResolution.exists_lift`: lifts that keep degrees exist.
* `FloerLinks.Webster.RightCutResolution.IsLift.map_eq_zero`: a lift of zero kills the cycles.
* `FloerLinks.Webster.RightCutResolution.IsLift.bijOn`: lifts of isomorphisms are bijective on
  cycles.
* `FloerLinks.Webster.RightCutResolution.isTorAcyclic_term_iff`: the higher `Tor` of the last
  term are those of the resolved module above the cut.
-/

noncomputable section

universe u v

open CategoryTheory MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

section Lifting

variable {R P M M' : Type u} [Ring R] [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

/-- A map into the image of `d` factors through `d` if the source is projective or `d` is
injective. -/
theorem exists_comp_eq_of_mem_range (h : P →ₗ[R] M) (d : M' →ₗ[R] M)
    (hr : ∀ x, h x ∈ LinearMap.range d) (hP : Module.Projective R P ∨ Function.Injective d) :
    ∃ g : P →ₗ[R] M', ∀ x, d (g x) = h x := by
  rcases hP with hP | hd
  · obtain ⟨g, hg⟩ := Module.projective_lifting_property d.rangeRestrict
      (h.codRestrict (LinearMap.range d) hr) d.surjective_rangeRestrict
    exact ⟨g, fun x => congrArg Subtype.val (LinearMap.congr_fun hg x)⟩
  · refine ⟨(LinearEquiv.ofInjective d hd).symm.toLinearMap ∘ₗ
      h.codRestrict (LinearMap.range d) hr, fun x => ?_⟩
    exact congrArg Subtype.val
      ((LinearEquiv.ofInjective d hd).apply_symm_apply ⟨h x, hr x⟩)

end Lifting

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜]

section Degrees

variable {M N : RightGradedModuleCat 𝒜 ℤ}

omit [GradedAlgebra 𝒜] in
/-- A homogeneous element moves the components. -/
theorem proj_op_smul {n z : ℤ} {a : A} (ha : a ∈ 𝒜 n) (y : N) :
    N.proj (z + n) (op a • y) = op a • N.proj z y := by
  induction y using N.induction_deg with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | homogeneous z' y hy =>
    have h := N.smul_mem ha hy
    rw [Int.cast_id] at h
    by_cases hz : z' = z
    · subst hz
      rw [N.proj_of_mem hy, N.proj_of_mem h]
    · rw [N.proj_of_mem_ne hy hz, N.proj_of_mem_ne h (by omega), smul_zero]

/-- The part of degree zero of a linear map. -/
theorem exists_hom_proj (g : M →ₗ[Aᵐᵒᵖ] N) :
    ∃ g₀ : M ⟶ N, ∀ z, ∀ x ∈ M.deg z, g₀.1 x = N.proj z (g x) := by
  classical
  let : DirectSum.Decomposition M.deg := M.isInternal.chooseDecomposition
  let f : M →+ N := (DirectSum.toAddMonoid fun z =>
    ((N.proj z).comp g.toAddMonoidHom).comp (M.deg z).subtype).comp
      (DirectSum.decomposeAddEquiv M.deg).toAddMonoidHom
  have hf : ∀ z, ∀ x ∈ M.deg z, f x = N.proj z (g x) := fun z x hx => by
    show DirectSum.toAddMonoid _ (DirectSum.decompose M.deg x) = _
    rw [DirectSum.decompose_of_mem _ hx, DirectSum.toAddMonoid_of]
    rfl
  refine ⟨⟨{ toFun := f, map_add' := map_add f, map_smul' := fun b x => ?_ },
    fun z x hx => (hf z x hx).symm ▸ N.proj_mem z _⟩, hf⟩
  show f (b • x) = b • f x
  obtain ⟨a, rfl⟩ := MulOpposite.op_surjective b
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a a' ha ha' => rw [op_add, add_smul, map_add, ha, ha', add_smul]
  | @homogeneous n a =>
    induction x using M.induction_deg with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | homogeneous z x hx =>
      have h := M.smul_mem a.2 hx
      rw [Int.cast_id] at h
      rw [hf _ _ h, hf z x hx, map_smul, proj_op_smul a.2]

/-- A map that keeps degrees lifts to one along such a map, if it lifts. -/
theorem exists_hom_comp_eq {P : RightGradedModuleCat 𝒜 ℤ} (h : P ⟶ N) (d : M ⟶ N)
    (hr : ∀ x, h.1 x ∈ LinearMap.range d.1)
    (hP : Module.Projective Aᵐᵒᵖ P ∨ Function.Injective d.1) :
    ∃ g : P ⟶ M, ∀ x, d.1 (g.1 x) = h.1 x := by
  obtain ⟨g, hg⟩ := exists_comp_eq_of_mem_range h.1 d.1 hr hP
  obtain ⟨g₀, hg₀⟩ := exists_hom_proj g
  refine ⟨g₀, fun x => ?_⟩
  induction x using P.induction_deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | homogeneous z x hx =>
    rw [hg₀ z x hx, RightGradedModuleCat.map_proj, hg, N.proj_of_mem (h.2 z x hx)]

end Degrees

/-- A resolution of a graded right module cut at the degree `t`: exact, zero above `t`, and with
projective terms below `t`. -/
structure RightCutResolution (N : RightGradedModuleCat 𝒜 ℤ) (t : ℕ) where
  /-- The terms. -/
  term : ℕ → RightGradedModuleCat 𝒜 ℤ
  /-- The differentials. -/
  d : ∀ q, term (q + 1) ⟶ term q
  /-- The augmentation. -/
  aug : term 0 ⟶ N
  /-- The augmentation is onto. -/
  surjective_aug : Function.Surjective aug.1
  /-- It is exact at the first term. -/
  exact_aug : Function.Exact (d 0).1 aug.1
  /-- It is exact at the other terms. -/
  exact : ∀ q, Function.Exact (d (q + 1)).1 (d q).1
  /-- Nothing is above the cut. -/
  subsingleton : ∀ q, t < q → Subsingleton (term q)
  /-- The terms below the cut are projective. -/
  projective : ∀ q, q < t → Module.Projective Aᵐᵒᵖ (term q)

namespace RightCutResolution

variable {N N' N'' : RightGradedModuleCat 𝒜 ℤ} {t : ℕ} (R : RightCutResolution N t)
  (R' : RightCutResolution N' t) (R'' : RightCutResolution N'' t)

omit [GradedAlgebra 𝒜] in
/-- The differentials compose to zero. -/
theorem d_d (q : ℕ) (x : R.term (q + 2)) : (R.d q).1 ((R.d (q + 1)).1 x) = 0 :=
  (R.exact q).apply_apply_eq_zero x

omit [GradedAlgebra 𝒜] in
/-- The augmentation kills the first differential. -/
theorem aug_d (x : R.term 1) : R.aug.1 ((R.d 0).1 x) = 0 :=
  R.exact_aug.apply_apply_eq_zero x

omit [GradedAlgebra 𝒜] in
/-- The differential at the cut is injective. -/
theorem d_injective {q : ℕ} (hq : t ≤ q + 1) : Function.Injective (R.d q).1 :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨y, rfl⟩ := (R.exact q x).1 hx
    have := R.subsingleton (q + 2) (by omega)
    rw [Subsingleton.elim y 0, map_zero]

omit [GradedAlgebra 𝒜] in
/-- Cut at zero, the augmentation is injective. -/
theorem aug_injective (ht : t = 0) : Function.Injective R.aug.1 :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨y, rfl⟩ := (R.exact_aug x).1 hx
    have := R.subsingleton 1 (by omega)
    rw [Subsingleton.elim y 0, map_zero]

omit [GradedAlgebra 𝒜] in
/-- A differential either starts at a projective term or is injective. -/
theorem projective_or_injective (q : ℕ) :
    Module.Projective Aᵐᵒᵖ (R.term (q + 1)) ∨ Function.Injective (R'.d q).1 :=
  (lt_or_ge (q + 1) t).imp (R.projective (q + 1)) R'.d_injective

variable (H : Type u) [AddCommGroup H] [Module A H]

/-- The cycles of the resolution tensored with `H`. -/
def cycles : ∀ q, AddSubgroup (BalancedTensorProduct A (R.term q) H)
  | 0 => ⊤
  | q + 1 => (map (R.d q).1 (LinearMap.id : H →ₗ[A] H)).ker

variable {R R' R''}

/-- A family of maps of the terms lifting a map of the resolved modules. -/
def IsLift (f : N →ₗ[Aᵐᵒᵖ] N') (F : ∀ q, R.term q →ₗ[Aᵐᵒᵖ] R'.term q) : Prop :=
  (∀ x, R'.aug.1 (F 0 x) = f (R.aug.1 x)) ∧
    ∀ q x, (R'.d q).1 (F (q + 1) x) = F q ((R.d q).1 x)

omit [GradedAlgebra 𝒜] in
/-- The identity lifts itself. -/
theorem IsLift.id : IsLift (R := R) (R' := R) LinearMap.id fun _ => LinearMap.id :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

omit [GradedAlgebra 𝒜] in
/-- Lifts compose. -/
theorem IsLift.comp {f : N →ₗ[Aᵐᵒᵖ] N'} {g : N' →ₗ[Aᵐᵒᵖ] N''}
    {F : ∀ q, R.term q →ₗ[Aᵐᵒᵖ] R'.term q} {G : ∀ q, R'.term q →ₗ[Aᵐᵒᵖ] R''.term q}
    (hg : IsLift g G) (hf : IsLift f F) : IsLift (g ∘ₗ f) fun q => G q ∘ₗ F q :=
  ⟨fun x => (hg.1 _).trans (congrArg g (hf.1 x)),
    fun q x => (hg.2 q _).trans (congrArg (G q) (hf.2 q x))⟩

omit [GradedAlgebra 𝒜] in
/-- Lifts subtract. -/
theorem IsLift.sub {f g : N →ₗ[Aᵐᵒᵖ] N'} {F G : ∀ q, R.term q →ₗ[Aᵐᵒᵖ] R'.term q}
    (hf : IsLift f F) (hg : IsLift g G) : IsLift (f - g) fun q => F q - G q :=
  ⟨fun x => by simp only [LinearMap.sub_apply, map_sub, hf.1, hg.1],
    fun q x => by simp only [LinearMap.sub_apply, map_sub, hf.2, hg.2]⟩

/-- **A map that keeps degrees has a lift that keeps them.** -/
theorem exists_lift (R : RightCutResolution N t) (R' : RightCutResolution N' t) (f : N ⟶ N') :
    ∃ F : ∀ q, R.term q ⟶ R'.term q, IsLift (R := R) (R' := R') f.1 fun q => (F q).1 := by
  classical
  have h0 : ∀ x, (R.aug ≫ f).1 x ∈ LinearMap.range R'.aug.1 := fun x => R'.surjective_aug _
  obtain ⟨F₀, hF₀⟩ := exists_hom_comp_eq (R.aug ≫ f) R'.aug h0
    ((Nat.eq_zero_or_pos t).symm.imp (R.projective 0) R'.aug_injective)
  let S : ℕ → Type u := fun q =>
    {F : R.term q ⟶ R'.term q // ∀ x, F.1 ((R.d q).1 x) ∈ LinearMap.range (R'.d q).1}
  have next' : ∀ q (s : S q), ∃ s' : S (q + 1),
      ∀ x, (R'.d q).1 (s'.1.1 x) = s.1.1 ((R.d q).1 x) := fun q s => by
    obtain ⟨g, hg⟩ := exists_hom_comp_eq (R.d q ≫ s.1) (R'.d q) s.2
      (R.projective_or_injective R' q)
    refine ⟨⟨g, fun x => (R'.exact q _).1 ((hg _).trans ?_)⟩, hg⟩
    show s.1.1 ((R.d q).1 ((R.d (q + 1)).1 x)) = 0
    rw [R.d_d, map_zero]
  choose next hnext using next'
  let s : ∀ q, S q := fun q => Nat.rec
    ⟨F₀, fun x => (R'.exact_aug _).1 ((hF₀ _).trans (by
      show f.1 (R.aug.1 ((R.d 0).1 x)) = 0
      rw [R.aug_d, map_zero]))⟩ next q
  exact ⟨fun q => (s q).1, hF₀, fun q x => hnext q (s q) x⟩

variable {H}

omit [GradedAlgebra 𝒜] in
/-- Lifts take cycles to cycles. -/
theorem IsLift.map_mem_cycles {f : N →ₗ[Aᵐᵒᵖ] N'} {F : ∀ q, R.term q →ₗ[Aᵐᵒᵖ] R'.term q}
    (hF : IsLift f F) : ∀ {q : ℕ} {z : BalancedTensorProduct A (R.term q) H},
      z ∈ R.cycles H q → map (F q) LinearMap.id z ∈ R'.cycles H q
  | 0, _, _ => trivial
  | q + 1, z, hz => by
    show map (R'.d q).1 LinearMap.id (map (F (q + 1)) LinearMap.id z) = 0
    have hz' : map (R.d q).1 (LinearMap.id : H →ₗ[A] H) z = 0 := hz
    rw [map_map, show (R'.d q).1 ∘ₗ F (q + 1) = F q ∘ₗ (R.d q).1 from LinearMap.ext (hF.2 q),
      ← map_map, hz', map_zero]

omit [GradedAlgebra 𝒜] in
/-- Below the cut a lift of zero is null homotopic. -/
theorem IsLift.exists_homotopy {F : ∀ q, R.term q →ₗ[Aᵐᵒᵖ] R'.term q}
    (hF : IsLift (0 : N →ₗ[Aᵐᵒᵖ] N') F) : ∀ q, q < t → ∃ h : R.term q →ₗ[Aᵐᵒᵖ] R'.term (q + 1),
      ∀ x, F q ((R.d q).1 x) = (R'.d q).1 (h ((R.d q).1 x)) := by
  intro q
  induction q with
  | zero =>
    intro ht
    obtain ⟨h, hh⟩ := exists_comp_eq_of_mem_range (F 0) (R'.d 0).1
      (fun x => (R'.exact_aug _).1 (hF.1 x)) (.inl (R.projective 0 ht))
    exact ⟨h, fun x => (hh _).symm⟩
  | succ q ih =>
    intro ht
    obtain ⟨h, hh⟩ := ih (by omega)
    obtain ⟨h', hh'⟩ := exists_comp_eq_of_mem_range (F (q + 1) - h ∘ₗ (R.d q).1) (R'.d (q + 1)).1
      (fun x => (R'.exact q _).1 (by
        rw [LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hF.2, ← hh, sub_self]))
      (.inl (R.projective (q + 1) ht))
    refine ⟨h', fun x => ?_⟩
    rw [hh', LinearMap.sub_apply, LinearMap.comp_apply, R.d_d, map_zero, sub_zero]

omit [GradedAlgebra 𝒜] in
/-- **A lift of zero kills the cycles at the cut.** -/
theorem IsLift.map_eq_zero {F : ∀ q, R.term q →ₗ[Aᵐᵒᵖ] R'.term q}
    (hF : IsLift (0 : N →ₗ[Aᵐᵒᵖ] N') F) {z : BalancedTensorProduct A (R.term t) H}
    (hz : z ∈ R.cycles H t) : map (F t) LinearMap.id z = 0 := by
  rcases t with _ | s
  · rw [show F 0 = 0 from LinearMap.ext fun x => R'.aug_injective rfl (by simp [hF.1])]
    induction z using tmul_induction with
    | zero => simp
    | tmul m h => simp
    | add a b ha hb => rw [map_add, ha trivial, hb trivial, add_zero]
  · obtain ⟨h, hh⟩ := hF.exists_homotopy s s.lt_succ_self
    have hz' : map (R.d s).1 (LinearMap.id : H →ₗ[A] H) z = 0 := hz
    rw [show F (s + 1) = h ∘ₗ (R.d s).1 from LinearMap.ext fun x =>
        R'.d_injective le_rfl ((hF.2 s x).trans (hh x)),
      show map (h ∘ₗ (R.d s).1) (LinearMap.id : H →ₗ[A] H) z =
        map h LinearMap.id (map (R.d s).1 LinearMap.id z) by rw [map_map, LinearMap.id_comp],
      hz', map_zero]

omit [GradedAlgebra 𝒜] in
/-- Two lifts of a map agree on the cycles at the cut. -/
theorem IsLift.map_eq_map {f : N →ₗ[Aᵐᵒᵖ] N'} {F G : ∀ q, R.term q →ₗ[Aᵐᵒᵖ] R'.term q}
    (hF : IsLift f F) (hG : IsLift f G) {z : BalancedTensorProduct A (R.term t) H}
    (hz : z ∈ R.cycles H t) : map (F t) LinearMap.id z = map (G t) LinearMap.id z := by
  have h0 : IsLift (R := R) (R' := R') (0 : N →ₗ[Aᵐᵒᵖ] N') fun q => F q - G q := by
    simpa using hF.sub hG
  refine sub_eq_zero.1 (Eq.trans ?_ (h0.map_eq_zero (H := H) hz))
  clear hz
  induction z using tmul_induction with
  | zero => simp
  | tmul m h => simp
  | add a b ha hb => simp only [map_add, add_sub_add_comm, ha, hb]

omit [GradedAlgebra 𝒜] in
/-- Lifts of inverse maps are inverse on the cycles at the cut. -/
theorem IsLift.bijOn {f : N →ₗ[Aᵐᵒᵖ] N'} {g : N' →ₗ[Aᵐᵒᵖ] N}
    {F : ∀ q, R.term q →ₗ[Aᵐᵒᵖ] R'.term q} {G : ∀ q, R'.term q →ₗ[Aᵐᵒᵖ] R.term q}
    (hF : IsLift f F) (hG : IsLift g G) (hgf : g ∘ₗ f = LinearMap.id)
    (hfg : f ∘ₗ g = LinearMap.id) :
    Set.BijOn (map (F t) (LinearMap.id : H →ₗ[A] H)) (R.cycles H t) (R'.cycles H t) := by
  have hid : ∀ {M : RightGradedModuleCat 𝒜 ℤ} {S : RightCutResolution M t}
      {L : ∀ q, S.term q →ₗ[Aᵐᵒᵖ] S.term q}, IsLift LinearMap.id L →
      ∀ z ∈ S.cycles H t, map (L t) LinearMap.id z = z := fun hL z hz => by
    rw [hL.map_eq_map IsLift.id hz, map_id]
  have hGF := hG.comp hF
  have hFG := hF.comp hG
  rw [hgf] at hGF
  rw [hfg] at hFG
  refine Set.BijOn.mk (fun z hz => hF.map_mem_cycles hz) (fun x hx y hy h => ?_) fun y hy => ?_
  · have e : ∀ z, map (G t) LinearMap.id (map (F t) LinearMap.id z) =
        map (G t ∘ₗ F t) (LinearMap.id : H →ₗ[A] H) z := fun z => by rw [map_map, LinearMap.id_comp]
    rw [← hid hGF x hx, ← hid hGF y hy, ← e, ← e, h]
  · exact ⟨map (G t) LinearMap.id y, hG.map_mem_cycles hy, by
      rw [map_map]; exact hid hFG y hy⟩

end RightCutResolution

/-! ### The higher `Tor` of the last term -/

omit [GradedAlgebra 𝒜] in
/-- The higher `Tor` of the last term of a cut exact sequence are those above the cut. -/
theorem isTorAcyclic_iff_of_cut {H : Type u} [AddCommGroup H] [Module A H] :
    ∀ (t : ℕ) {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M] {T : ℕ → Type u}
      [∀ q, AddCommGroup (T q)] [∀ q, Module Aᵐᵒᵖ (T q)] (e : T 0 →ₗ[Aᵐᵒᵖ] M)
      (d : ∀ q, T (q + 1) →ₗ[Aᵐᵒᵖ] T q), Function.Surjective e → Function.Exact (d 0) e →
      (∀ q, Function.Exact (d (q + 1)) (d q)) → (∀ q, t < q → Subsingleton (T q)) →
      (∀ q, q < t → Module.Projective Aᵐᵒᵖ (T q)) →
      (IsTorAcyclic A (T t) H ↔ ∀ p, TorVanishes A M (p + t) H) := by
  intro t
  induction t with
  | zero =>
    intro M _ _ T _ _ e d he h0 _ hz _
    have hinj : Function.Injective e := (injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨y, rfl⟩ := (h0 x).1 hx
      have := hz 1 Nat.one_pos
      rw [Subsingleton.elim y 0, map_zero]
    let E := LinearEquiv.ofBijective e ⟨hinj, he⟩
    exact ⟨fun h p => (h p).congr_left E, fun h p => (h p).congr_left E.symm⟩
  | succ t ih =>
    intro M _ _ T _ _ e d he h0 hex hz hp
    have := hp 0 (Nat.succ_pos t)
    refine (ih (T := fun q => T (q + 1))
      ((d 0).codRestrict (LinearMap.ker e) fun x => h0.apply_apply_eq_zero x)
      (fun q => d (q + 1)) (fun y => ?_) (fun x => ?_) (fun q => hex (q + 1))
      (fun q hq => hz (q + 1) (by omega)) fun q hq => hp (q + 1) (by omega)).trans
      (forall_congr' fun p => (torVanishes_succ_iff_left (LinearMap.ker e).injective_subtype
        (LinearMap.exact_subtype_ker_map e) he (p + t)).symm)
    · obtain ⟨x, hx⟩ := (h0 y.1).1 y.2
      exact ⟨x, Subtype.ext hx⟩
    · rw [← (hex 0) x, Subtype.ext_iff]
      rfl

omit [GradedAlgebra 𝒜] in
/-- **The higher `Tor` of the last term are those of the resolved module above the cut.** -/
theorem RightCutResolution.isTorAcyclic_term_iff {N : RightGradedModuleCat 𝒜 ℤ} {t : ℕ}
    (R : RightCutResolution N t) {H : Type u} [AddCommGroup H] [Module A H] :
    IsTorAcyclic A (R.term t) H ↔ ∀ p, TorVanishes A N (p + t) H :=
  isTorAcyclic_iff_of_cut t R.aug.1 (fun q => (R.d q).1) R.surjective_aug R.exact_aug R.exact
    R.subsingleton R.projective

end FloerLinks.Webster

end
