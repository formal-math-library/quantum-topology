/-
Setting the marked variables of a free module on monomial generators to zero preserves
quasi-isomorphisms.
-/
import Canon.Lemmas.Homology.MonomialGenerators
import Canon.Lemmas.Homology.QuasiIso

/-!
# Setting marked variables to zero preserves quasi-isomorphisms

For the free modules on monomial generators `(x, m)` of `MonomialGenerators`:

* `MonomialGenerators.varFree Z` is the part in which no variable of the finite set `Z` occurs,
  and `MonomialGenerators.killVars Z` is the projection onto it, which puts the variables of `Z`
  to zero;
* `MonomialGenerators.isQuotientByVariable`: for a family `d Z` of square-zero endomorphisms that
  commute with the variables and with the maps `killVar j`, the part free of `insert j Z` with
  `d (insert j Z)` is the quotient of the part free of `Z` with `d Z` by the variable `U_j`;
* `MonomialGenerators.quasiIsoOn_killVars_comp`: a quasi-isomorphism between two such families
  that carries marked variables to marked variables stays a quasi-isomorphism when the marked
  variables are put to zero on both sides, one at a time, by the five lemma
  `SubquotientHomology.QuasiIsoOn.quotient`.
-/

namespace MonomialGenerators

open SubquotientHomology

variable {k : Type*} [Ring k] {σ σ' ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']

section Defs

variable (k σ)

/-- The span of the generators `(x, m)` whose exponents vanish on `Z`: the part of the free
module in which no variable of `Z` occurs. -/
def varFree (Z : Finset ι) : Submodule k ((σ × (ι → ℕ)) →₀ k) :=
  Finsupp.supported k k {p : σ × (ι → ℕ) | ∀ i ∈ Z, p.2 i = 0}

/-- Putting `U_j = 0` for all `j` in `Z`: the generators `(x, m)` whose exponents vanish on `Z`
are kept, the others go to zero. -/
noncomputable def killVars (Z : Finset ι) : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k) :=
  (Finsupp.supported k k {p : σ × (ι → ℕ) | ∀ i ∈ Z, p.2 i = 0}).subtype ∘ₗ
    Finsupp.restrictDom k k {p : σ × (ι → ℕ) | ∀ i ∈ Z, p.2 i = 0}

end Defs

section Basic

omit [DecidableEq ι] in
/-- Membership in `varFree Z`: the element vanishes at every generator whose exponents do not
vanish on `Z`. -/
theorem mem_varFree {Z : Finset ι} {c : (σ × (ι → ℕ)) →₀ k} :
    c ∈ varFree k σ Z ↔ ∀ p, c p ≠ 0 → ∀ i ∈ Z, p.2 i = 0 := by
  rw [varFree, Finsupp.mem_supported']
  constructor
  · intro h p hp
    by_contra hn
    exact hp (h p hn)
  · intro h p hp
    by_contra hn
    exact hp (h p hn)

omit [DecidableEq ι] in
/-- Every element is free of the empty set of variables. -/
theorem varFree_empty : varFree k σ (∅ : Finset ι) = ⊤ := by
  refine eq_top_iff.2 fun c _ => mem_varFree.2 fun p _ i hi => ?_
  exact absurd hi (Finset.notMem_empty i)

omit [DecidableEq ι] in
/-- An element free of a set of variables is free of every smaller set. -/
theorem varFree_anti {Z Z' : Finset ι} (h : Z ⊆ Z') : varFree k σ Z' ≤ varFree k σ Z := by
  intro c hc
  rw [mem_varFree] at hc ⊢
  exact fun p hp i hi => hc p hp i (h hi)

omit [DecidableEq ι] in
/-- Value of `killVars Z c` at a generator. -/
theorem killVars_apply (Z : Finset ι) (c : (σ × (ι → ℕ)) →₀ k) (p : σ × (ι → ℕ)) :
    killVars k σ Z c p = if ∀ i ∈ Z, p.2 i = 0 then c p else 0 := by
  simp [killVars, Finsupp.filter_apply]

omit [DecidableEq ι] in
/-- The value of `killVars Z` on a generator. -/
theorem killVars_single (Z : Finset ι) (p : σ × (ι → ℕ)) (c : k) :
    killVars k σ Z (Finsupp.single p c) =
      if ∀ i ∈ Z, p.2 i = 0 then Finsupp.single p c else 0 := by
  classical
  ext q
  rw [killVars_apply]
  by_cases hq : q = p
  · subst hq
    split_ifs <;> simp
  · rw [Finsupp.single_apply, if_neg (Ne.symm hq)]
    split_ifs <;> simp [Ne.symm hq]

omit [DecidableEq ι] in
/-- Putting no variable to zero changes nothing. -/
theorem killVars_empty : killVars k σ (∅ : Finset ι) = LinearMap.id := by
  ext p q
  simp [killVars_apply]

/-- Putting the variables of `insert j Z` to zero is putting those of `Z` to zero and then
`U_j`. -/
theorem killVars_insert (j : ι) (Z : Finset ι) :
    killVars k σ (insert j Z) = killVar k σ j ∘ₗ killVars k σ Z := by
  ext p q
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, killVar_apply,
    killVars_apply, Finset.forall_mem_insert]
  by_cases h1 : q.2 j = 0 <;> by_cases h2 : ∀ i ∈ Z, q.2 i = 0 <;> simp [h1, h2]

omit [DecidableEq ι] in
/-- `killVars Z` takes its values in `varFree Z`. -/
theorem killVars_mem_varFree (Z : Finset ι) (c : (σ × (ι → ℕ)) →₀ k) :
    killVars k σ Z c ∈ varFree k σ Z := by
  rw [mem_varFree]
  intro p hp
  rw [killVars_apply] at hp
  by_contra h
  exact hp (if_neg h)

omit [DecidableEq ι] in
/-- `killVars Z` maps the span of the generators of degree `g` into the span of the generators
of degree `g` whose exponents vanish on `Z`. -/
theorem killVars_mem_piece {Γ : Type*} (deg : σ × (ι → ℕ) → Γ) (Z : Finset ι) (g : Γ)
    {c : (σ × (ι → ℕ)) →₀ k} (hc : c ∈ piece k deg ∅ g) :
    killVars k σ Z c ∈ piece k deg Z g := by
  rw [mem_piece] at hc ⊢
  intro p hp
  rw [killVars_apply] at hp
  split_ifs at hp with hZ
  · exact ⟨hZ, (hc p hp).2⟩
  · exact absurd rfl hp

/-- Multiplication by a variable outside `Z` commutes with `killVars Z`. -/
theorem killVars_comp_mulVar {j : ι} {Z : Finset ι} (hj : j ∉ Z) :
    killVars k σ Z ∘ₗ mulVar k σ j = mulVar k σ j ∘ₗ killVars k σ Z := by
  refine Finsupp.lhom_ext fun p c => ?_
  have h2 : (∀ i ∈ Z, (p.2 + Pi.single j 1 : ι → ℕ) i = 0) ↔ ∀ i ∈ Z, p.2 i = 0 := by
    refine forall₂_congr fun i hi => ?_
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [Pi.single_eq_of_ne hij]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mulVar_single, killVars_single,
    killVars_single]
  by_cases h : ∀ i ∈ Z, p.2 i = 0
  · rw [if_pos h, if_pos (h2.2 h), mulVar_single]
  · rw [if_neg h, if_neg (fun h' => h (h2.1 h')), map_zero]

/-- `killVar j` kills the multiples of `U_j`. -/
theorem killVar_mulVar (j : ι) (c : (σ × (ι → ℕ)) →₀ k) : killVar k σ j (mulVar k σ j c) = 0 := by
  rw [← LinearMap.mem_ker, ker_killVar]
  exact LinearMap.mem_range_self _ c

/-- An element differs from its image under `killVar j` by a multiple of `U_j`. -/
theorem sub_killVar_mem_range (j : ι) (c : (σ × (ι → ℕ)) →₀ k) :
    c - killVar k σ j c ∈ LinearMap.range (mulVar k σ j) := by
  rw [← ker_killVar, LinearMap.mem_ker, map_sub, sub_eq_zero]
  refine (killVar_eq_self j _ fun p hp => ?_).symm
  rw [killVar_apply] at hp
  by_contra h
  exact hp (if_neg h)

omit [DecidableEq ι] in
/-- `killVar j` fixes the elements free of a set of variables containing `j`. -/
theorem killVar_eq_self_of_mem_varFree {j : ι} {Z : Finset ι} (hj : j ∈ Z)
    {c : (σ × (ι → ℕ)) →₀ k} (hc : c ∈ varFree k σ Z) : killVar k σ j c = c :=
  killVar_eq_self j c fun p hp => mem_varFree.1 hc p hp j hj

/-- `killVar j` maps `varFree Z` into `varFree (insert j Z)`. -/
theorem killVar_mem_varFree_insert (j : ι) {Z : Finset ι} {c : (σ × (ι → ℕ)) →₀ k}
    (hc : c ∈ varFree k σ Z) : killVar k σ j c ∈ varFree k σ (insert j Z) := by
  rw [mem_varFree] at hc ⊢
  intro p hp i hi
  rw [killVar_apply] at hp
  split_ifs at hp with hpj
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hpj
    · exact hc p hp i hi
  · exact absurd rfl hp

/-- Multiplication by a variable outside `Z` maps `varFree Z` into itself. -/
theorem mulVar_mem_varFree {j : ι} {Z : Finset ι} (hj : j ∉ Z) {c : (σ × (ι → ℕ)) →₀ k}
    (hc : c ∈ varFree k σ Z) : mulVar k σ j c ∈ varFree k σ Z := by
  rw [mem_varFree] at hc ⊢
  intro p hp i hi
  by_cases hpj : p.2 j = 0
  · exact absurd (mulVar_apply_of_eq_zero j c p hpj) hp
  · have hq : p = ((p.1, p.2 - Pi.single j 1).1, (p.1, p.2 - Pi.single j 1).2 + Pi.single j 1) := by
      ext l
      · rfl
      · by_cases hlj : l = j
        · subst hlj
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [Pi.single_eq_of_ne hlj]
    rw [hq, mulVar_apply_add] at hp
    have := hc _ hp i hi
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simpa [Pi.single_eq_of_ne hij] using this

/-- If `U_j a` is free of the variables of `Z` then so is `a`. -/
theorem mem_varFree_of_mulVar_mem {j : ι} {Z : Finset ι} {a : (σ × (ι → ℕ)) →₀ k}
    (ha : mulVar k σ j a ∈ varFree k σ Z) : a ∈ varFree k σ Z := by
  rw [mem_varFree] at ha ⊢
  intro p hp i hi
  have := ha (p.1, p.2 + Pi.single j 1) (by rwa [mulVar_apply_add]) i hi
  simp only [Pi.add_apply] at this
  omega

end Basic

section Family

variable {d : Finset ι → ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k)}

/-- A family of endomorphisms compatible with the maps `killVar j` preserves the parts free of
its index sets. -/
theorem map_mem_varFree (hdK : ∀ Z j, killVar k σ j ∘ₗ d Z = d (insert j Z) ∘ₗ killVar k σ j)
    {Z : Finset ι} {c : (σ × (ι → ℕ)) →₀ k} (hc : c ∈ varFree k σ Z) :
    d Z c ∈ varFree k σ Z := by
  rw [mem_varFree]
  intro p hp i hi
  have h1 : killVar k σ i (d Z c) = d Z c := by
    have := LinearMap.congr_fun (hdK Z i) c
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, Finset.insert_eq_of_mem hi,
      killVar_eq_self_of_mem_varFree hi hc] at this
  rw [← h1, killVar_apply] at hp
  by_contra h
  exact hp (if_neg h)

/-- **The quotient by a variable.**  For a family `d Z` of square-zero endomorphisms that
commute with the variables and with the maps `killVar j`, and a variable `j` outside `Z`, the
part free of `insert j Z` with `d (insert j Z)` is the quotient of the part free of `Z` with
`d Z` by multiplication by `U_j`, through `killVar j`. -/
theorem isQuotientByVariable (hdd : ∀ Z, d Z ∘ₗ d Z = 0)
    (hdU : ∀ Z j, mulVar k σ j ∘ₗ d Z = d Z ∘ₗ mulVar k σ j)
    (hdK : ∀ Z j, killVar k σ j ∘ₗ d Z = d (insert j Z) ∘ₗ killVar k σ j)
    {Z : Finset ι} {j : ι} (hj : j ∉ Z) :
    IsQuotientByVariable (d Z) (mulVar k σ j) (killVar k σ j) (d (insert j Z))
      (varFree k σ Z) (varFree k σ (insert j Z)) where
  d_mem _ hc := map_mem_varFree hdK hc
  u_mem _ hc := mulVar_mem_varFree hj hc
  π_mem _ hc := killVar_mem_varFree_insert j hc
  d_d c _ := LinearMap.congr_fun (hdd Z) c
  u_d c _ := LinearMap.congr_fun (hdU Z j) c
  u_inj c _ hc := mulVar_injective j (hc.trans (map_zero _).symm)
  π_surj w hw := ⟨w, varFree_anti (Finset.subset_insert j Z) hw,
    killVar_eq_self_of_mem_varFree (Finset.mem_insert_self j Z) hw⟩
  π_ker c hc h0 := by
    have : c ∈ LinearMap.range (mulVar k σ j) := by
      rw [← ker_killVar]
      exact h0
    obtain ⟨a, rfl⟩ := this
    exact ⟨a, mem_varFree_of_mulVar_mem hc, rfl⟩
  π_u c _ := killVar_mulVar j c
  π_d c _ := LinearMap.congr_fun (hdK Z j) c

end Family

/-- **The iteration over the marked variables.**  Let `d Z` and `d' Z'` be families of
square-zero endomorphisms of the free modules on monomial generators, indexed by the finite sets
of variables, that commute with the variables and satisfy
`killVar j ∘ d Z = d (insert j Z) ∘ killVar j`.  Let `φ` be a chain map for `d ∅`, `d' ∅` that
carries the variable `m i` to the variable `m' i` and is a quasi-isomorphism.  Then for every
finite set `T` of marks, `killVars (T.image m') ∘ φ` is a chain map and a quasi-isomorphism from
the part free of the variables `m i`, `i ∈ T`, with `d (T.image m)`, to the part free of the
variables `m' i`, `i ∈ T`, with `d' (T.image m')`. -/
theorem quasiIsoOn_killVars_comp {L : Type*} [DecidableEq L]
    (d : Finset ι → ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k))
    (d' : Finset ι' → ((σ' × (ι' → ℕ)) →₀ k) →ₗ[k] ((σ' × (ι' → ℕ)) →₀ k))
    (hdd : ∀ Z, d Z ∘ₗ d Z = 0) (hdU : ∀ Z j, mulVar k σ j ∘ₗ d Z = d Z ∘ₗ mulVar k σ j)
    (hdK : ∀ Z j, killVar k σ j ∘ₗ d Z = d (insert j Z) ∘ₗ killVar k σ j)
    (hdd' : ∀ Z, d' Z ∘ₗ d' Z = 0)
    (hdU' : ∀ Z j, mulVar k σ' j ∘ₗ d' Z = d' Z ∘ₗ mulVar k σ' j)
    (hdK' : ∀ Z j, killVar k σ' j ∘ₗ d' Z = d' (insert j Z) ∘ₗ killVar k σ' j)
    {m : L → ι} {m' : L → ι'} (hm : Function.Injective m) (hm' : Function.Injective m')
    (φ : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ' × (ι' → ℕ)) →₀ k))
    (hφd : φ ∘ₗ d ∅ = d' ∅ ∘ₗ φ)
    (hφU : ∀ i, φ ∘ₗ mulVar k σ (m i) = mulVar k σ' (m' i) ∘ₗ φ)
    (hq : QuasiIsoOn (d ∅) (d' ∅) φ ⊤ ⊤) (T : Finset L) :
    (∀ c ∈ varFree k σ (T.image m),
        killVars k σ' (T.image m') (φ (d (T.image m) c)) =
          d' (T.image m') (killVars k σ' (T.image m') (φ c))) ∧
      QuasiIsoOn (d (T.image m)) (d' (T.image m')) (killVars k σ' (T.image m') ∘ₗ φ)
        (varFree k σ (T.image m)) (varFree k σ' (T.image m')) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.image_empty, Finset.image_empty, killVars_empty, varFree_empty, varFree_empty,
      LinearMap.id_comp]
    exact ⟨fun c _ => LinearMap.congr_fun hφd c, hq⟩
  | insert i T hi ih =>
    obtain ⟨ihd, ihq⟩ := ih
    have hj : m i ∉ T.image m := fun h => by
      obtain ⟨l, hl, e⟩ := Finset.mem_image.1 h
      exact hi (hm e ▸ hl)
    have hj' : m' i ∉ T.image m' := fun h => by
      obtain ⟨l, hl, e⟩ := Finset.mem_image.1 h
      exact hi (hm' e ▸ hl)
    rw [Finset.image_insert, Finset.image_insert, killVars_insert]
    -- the map `killVars (T.image m') ∘ φ` carries the variable `m i` to the variable `m' i`
    have hU : ∀ c, killVars k σ' (T.image m') (φ (mulVar k σ (m i) c)) =
        mulVar k σ' (m' i) (killVars k σ' (T.image m') (φ c)) := by
      intro c
      have h1 := LinearMap.congr_fun (hφU i) c
      have h2 := LinearMap.congr_fun (killVars_comp_mulVar (k := k) (σ := σ') hj') (φ c)
      simp only [LinearMap.comp_apply] at h1 h2
      rw [h1, h2]
    -- so, followed by `killVar (m' i)`, it does not see the difference between `x` and
    -- `killVar (m i) x`
    have hK : ∀ x, killVar k σ' (m' i) (killVars k σ' (T.image m') (φ (killVar k σ (m i) x))) =
        killVar k σ' (m' i) (killVars k σ' (T.image m') (φ x)) := by
      intro x
      obtain ⟨y, hy⟩ := sub_killVar_mem_range (m i) x
      have hx : x = killVar k σ (m i) x + mulVar k σ (m i) y := by
        rw [hy]
        abel
      conv_rhs => rw [hx]
      rw [map_add, map_add, map_add, hU, killVar_mulVar, add_zero]
    refine ⟨fun w hw => ?_, ?_⟩
    · have hw' : w ∈ varFree k σ (T.image m) :=
        varFree_anti (Finset.subset_insert _ _) hw
      have e1 : d (insert (m i) (T.image m)) w = killVar k σ (m i) (d (T.image m) w) := by
        have := LinearMap.congr_fun (hdK (T.image m) (m i)) w
        simp only [LinearMap.comp_apply] at this
        rw [this, killVar_eq_self_of_mem_varFree (Finset.mem_insert_self _ _) hw]
      have e2 := LinearMap.congr_fun (hdK' (T.image m') (m' i))
        (killVars k σ' (T.image m') (φ w))
      simp only [LinearMap.comp_apply] at e2
      rw [LinearMap.comp_apply, LinearMap.comp_apply, e1, hK, ihd w hw', e2]
    · refine QuasiIsoOn.quotient (isQuotientByVariable hdd hdU hdK hj)
        (isQuotientByVariable hdd' hdU' hdK' hj')
        (φ := killVars k σ' (T.image m') ∘ₗ φ) (fun c _ => killVars_mem_varFree _ _) ihd
        (fun c _ => hU c) (fun c _ => ?_) ihq
      simp only [LinearMap.comp_apply]
      exact hK c

end MonomialGenerators
