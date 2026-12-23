import Canon.Lemmas.Jacobi.Wheeling.StrutMove
import Canon.Lemmas.Jacobi.Wheeling.ContractKirchhoffSet
import Canon.Lemmas.Jacobi.Wheeling.ContractLocality
import Canon.Lemmas.Jacobi.Wheeling.LegsOnlyKernel
import Canon.Lemmas.Jacobi.Wheeling.TwoFactorMove

/-!
# The Wheeling theorem for two factors that share a colour

Let `A` and `B` be combinations of diagrams on plain colours that share the colour `a` only: the
legs of `A` lie at `a` and the colours of `P`, those of `B` at `a` and the colours of `Q`. Then
`χ ∘ ∂_Ω` at `a` carries `A * B` to the product of the images, up to link relators at the
colours of `P` and `Q`.

The proof reads `A` with its legs of colour `a` at a plain colour `t` and `B` with these legs at
a plain colour `v`. The exponential of the strut from `t` to `u` carries the legs of `B` over to
`t` and doubles the kernel at `x` that is contracted with `t`; the doubled kernel is the product
of the kernels at `x` and `u` up to link relators, which the contractions carry to link relators
at `P` and at `Q`.

## Main statements

* `Jacobi.TangleSpace.embedSites_symmetrizationAt_wheelingMap_mul_sub_mem`.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram GradedCompletion

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  {T : Type} [DecidableEq T] (κT κT' : T → SiteKind)
  [hκT : Fact (∀ s, κT s = SiteKind.interval ∨ κT s = SiteKind.asterisk)]
  {e e₂ e' : T → S} {r r₂ r' : S → Option T} (h : Function.IsPartialInv e r)
  (h₂ : Function.IsPartialInv e₂ r₂) (h' : Function.IsPartialInv e' r')
  (he : ∀ s, κ (e s) = κT s) (he₂ : ∀ s, κ (e₂ s) = κT s) (he' : ∀ s, κ (e' s) = κT' s)
  {x u : S} {a : T}

include h h₂ he he₂ in
/-- **The Wheeling theorem for two factors that share a colour.** Let the diagrams on the plain
colours `T` be read on `S` along `e`, along `e₂`, which differs from `e` at `a` only, and along
`e'`, which sends `a` to a strand `z` and agrees with `e` elsewhere, and let `x` and `u` be two
further plain colours of `S` for which the product of the kernels agrees with the doubled kernel
up to link relators. If the legs of `A` lie at `a` and `P` and those of `B` at `a` and `Q`, with
`P` and `Q` disjoint and without `a`, then `χ ∘ ∂_Ω` at `a` carries `A * B` to the product of
the images up to link relators at the colours of `P` and `Q`. -/
theorem embedSites_symmetrizationAt_wheelingMap_mul_sub_mem
    (hT : ∀ s, κT s = SiteKind.asterisk) (ha' : κT' a = SiteKind.interval)
    (hκT' : ∀ s, s ≠ a → κT' s = κT s)
    (hee₂ : ∀ s, s ≠ a → e s = e₂ s) (hee' : ∀ s, s ≠ a → e' s = e s)
    (hx : κ x = SiteKind.asterisk) (hu : κ u = SiteKind.asterisk) (hxu : x ≠ u)
    (hrx : r x = none) (hru : r u = none) (hrv : r (e₂ a) = none) (hrz : r (e' a) = none)
    (hr₂x : r₂ x = none) (hr₂u : r₂ u = none) (hr₂t : r₂ (e a) = none)
    (hr₂z : r₂ (e' a) = none) (hzx : e' a ≠ x) (hzu : e' a ≠ u)
    (hI : ∀ d, component (degreePart k κ) d (kernel k κ (e' a) x hzx hx *
          kernel k κ (e' a) u hzu hu)
        - component (degreePart k κ) d
            (doublingSeries k κ x u hx hu (kernel k κ (e' a) x hzx hx))
      ∈ linkRelators κ x ⊔ linkRelators κ u)
    {P Q : Finset T} (haP : a ∉ P) (haQ : a ∉ Q) (hPQ : Disjoint P Q) {A B : TangleSpace k κT}
    (hA : A ∈ legsOnly k κT ↑(insert a P)) (hB : B ∈ legsOnly k κT ↑(insert a Q)) :
    embedSites k κT' κ h' he'
          (symmetrizationAt k a κT κT' (Or.inl ⟨hT a, ha'⟩) hκT'
            (wheelingMap k a (Or.inl (hT a)) (A * B)))
        - embedSites k κT' κ h' he'
            (symmetrizationAt k a κT κT' (Or.inl ⟨hT a, ha'⟩) hκT'
              (wheelingMap k a (Or.inl (hT a)) A)) *
          embedSites k κT' κ h' he'
            (symmetrizationAt k a κT κT' (Or.inl ⟨hT a, ha'⟩) hκT'
              (wheelingMap k a (Or.inl (hT a)) B))
      ∈ ⨆ p ∈ P ∪ Q, linkRelators (k := k) κ (e p) := by
  classical
  -- the colours and their distinctness
  have hne : ∀ {s : S}, r s = none → ∀ t, e t ≠ s := fun {s} hs t hts => by
    rw [(h t s).mpr hts] at hs
    cases hs
  have hne₂ : ∀ {s : S}, r₂ s = none → ∀ t, e₂ t ≠ s := fun {s} hs t hts => by
    rw [(h₂ t s).mpr hts] at hs
    cases hs
  have ht : κ (e a) = SiteKind.asterisk := (he a).trans (hT a)
  have hv : κ (e₂ a) = SiteKind.asterisk := (he₂ a).trans (hT a)
  have htx := hne hrx a
  have htu := hne hru a
  have htv := hne hrv a
  have htz := hne hrz a
  have hvx := hne₂ hr₂x a
  have hvu := hne₂ hr₂u a
  have hvz := hne₂ hr₂z a
  -- the two factors
  set Ea := embedSites k κT κ h he A with hEa
  set Eb := embedSites k κT κ h₂ he₂ B with hEb
  have hEaS : Ea ∈ legsOnly k κ (e '' ↑(insert a P)) := embedSites_mem_legsOnly h he hA
  have hEbS : Eb ∈ legsOnly k κ (e₂ '' ↑(insert a Q)) := embedSites_mem_legsOnly h₂ he₂ hB
  have hA₀ : ∀ {s : S}, r s = none → s ∉ e '' (↑(insert a P) : Set T) :=
    fun hs ⟨t, _, hts⟩ => hne hs t hts
  have hB₀ : ∀ {s : S}, r₂ s = none → s ∉ e₂ '' (↑(insert a Q) : Set T) :=
    fun hs ⟨t, _, hts⟩ => hne₂ hs t hts
  have hfA : ∀ {s : S} (hs : κ s = SiteKind.asterisk), r s = none →
      legFree κ s (Or.inl hs) Ea = Ea :=
    fun hs hr => legFree_eq_self_of_mem_legsOnly hEaS (hA₀ hr) (Or.inl hs)
  have hfB : ∀ {s : S} (hs : κ s = SiteKind.asterisk), r₂ s = none →
      legFree κ s (Or.inl hs) Eb = Eb :=
    fun hs hr => legFree_eq_self_of_mem_legsOnly hEbS (hB₀ hr) (Or.inl hs)
  have hEaFree : Ea ∈ freeLegged (k := k) κ := mem_freeLegged_of_mem_legsOnly hEaS
    (by rintro _ ⟨t, _, rfl⟩; exact (he t).trans (hT t))
  set Θ₁ := contract (k := k) κ x (e a) hx ht with hΘ₁
  set Θ₂ := contract (k := k) κ u (e₂ a) hu hv with hΘ₂
  set Kx := fun d => component (degreePart k κ) d (kernel k κ (e' a) x hzx hx) with hKx
  set Ku := fun d => component (degreePart k κ) d (kernel k κ (e' a) u hzu hu) with hKu
  have hKxS : ∀ d, Kx d ∈ legsOnly k κ {e' a, x} := fun d => component_kernel_mem_legsOnly hzx hx d
  have hKuS : ∀ d, Ku d ∈ legsOnly k κ {e' a, u} := fun d => component_kernel_mem_legsOnly hzu hu d
  have hnot : ∀ {s b c : S}, s ≠ b → s ≠ c → s ∉ ({b, c} : Set S) := fun h1 h2 h3 =>
    h3.elim h1 h2
  set F : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
    Θ₂ ∘ₗ LinearMap.mulRight k Eb ∘ₗ Θ₁ ∘ₗ LinearMap.mulRight k Ea with hF
  have hFapply : ∀ X, F X = Θ₂ (Θ₁ (X * Ea) * Eb) := fun X => rfl
  obtain ⟨NA, hNA⟩ := exists_mem_legsLE k κT a A
  obtain ⟨NB, hNB⟩ := exists_mem_legsLE k κT a B
  obtain ⟨NAB, hNAB⟩ := exists_mem_legsLE k κT a (A * B)
  -- the exponential of the strut doubles the kernel
  have hdouble : ∀ d, Θ₁ (Kx d * embedSites k κT κ h he (A * B))
      = F (doubling κ x u hx hu (Kx d)) := by
    intro d
    obtain ⟨M, hM⟩ := exists_mem_legsLE k κ x (Kx d * Ea)
    set K := Kx d with hK
    have hMB : B ∈ legsLE k κT a (M + NB) := legsLE_mono k κT a (Nat.le_add_left _ _) hNB
    have hM' : K * Ea ∈ legsLE k κ x (M + NB) := legsLE_mono k κ x (Nat.le_add_right _ _) hM
    rw [embedSites_mul, ← hEa,
      ← sum_contract_struts_mul_embedSites_eq k κ κT h h₂ he he₂ hu (hT a) htu hee₂ hr₂u hr₂t hMB,
      ← hEb, ← hΘ₂, Finset.mul_sum, Finset.mul_sum, map_sum]
    have hterm : ∀ n, Θ₁ (K * (Ea * ((n.factorial : k)⁻¹ •
        Θ₂ (of k κ (struts (e a) u htu n) * Eb))))
        = Θ₂ (((n.factorial : k)⁻¹ • Θ₁ (K * Ea * of k κ (struts (e a) u htu n))) * Eb) := by
      intro n
      rw [mul_smul_comm, mul_smul_comm, map_smul, smul_mul_assoc, map_smul]
      congr 1
      have hKu' : legFree κ u (Or.inl hu) (K * Ea) = K * Ea := by
        rw [legFree_mul, hfA hu hru, legFree_eq_self_of_mem_legsOnly (hKxS d)
          (hnot hzu.symm hxu.symm) (Or.inl hu)]
      have hKv' : legFree κ (e₂ a) (Or.inl hv) (K * Ea) = K * Ea := by
        rw [legFree_mul, hfA hv hrv, legFree_eq_self_of_mem_legsOnly (hKxS d)
          (hnot hvz hvx) (Or.inl hv)]
      rw [← mul_assoc, hΘ₂, ← contract_mul_of_legFree_eq_left κ u (e₂ a) hu hv hKu' hKv', hΘ₁,
        contract_contract_comm κ hx ht hu hv hxu.symm hvx htu.symm htv.symm, ← mul_assoc,
        contract_mul_of_legFree_eq κ x (e a) hx ht _ (hfB hx hr₂x) (hfB ht hr₂t)]
    rw [Finset.sum_congr rfl fun n _ => hterm n, ← map_sum, ← Finset.sum_mul,
      hΘ₁, sum_contract_mul_of_struts hx ht hu htu hxu htx.symm hM', hFapply, doubling_mul,
      doubling_eq_self_of_mem_legsOnly hx hu hEaS (hA₀ hrx)]
  -- the product of the kernels gives the product of the images
  have hprod : ∀ d, F (component (degreePart k κ) d
      (kernel k κ (e' a) x hzx hx * kernel k κ (e' a) u hzu hu))
      = ∑ q ∈ Finset.antidiagonal d, Θ₁ (Kx q.1 * Ea) * Θ₂ (Ku q.2 * Eb) := by
    intro d
    rw [component_mul, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    change F (Kx q.1 * Ku q.2) = _
    have hKux : legFree κ x (Or.inl hx) (Ku q.2) = Ku q.2 :=
      legFree_eq_self_of_mem_legsOnly (hKuS q.2) (hnot hzx.symm hxu) (Or.inl hx)
    have hKut : legFree κ (e a) (Or.inl ht) (Ku q.2) = Ku q.2 :=
      legFree_eq_self_of_mem_legsOnly (hKuS q.2) (hnot htz htu) (Or.inl ht)
    have hP : Θ₁ (Kx q.1 * Ea) ∈ legsOnly k κ ({e' a, x} ∪ e '' ↑(insert a P)) :=
      contract_mem_legsOnly (mul_mem_legsOnly
        (legsOnly_mono Set.subset_union_left (hKxS q.1))
        (legsOnly_mono Set.subset_union_right hEaS)) _ _ hx ht
    have hPu : legFree κ u (Or.inl hu) (Θ₁ (Kx q.1 * Ea)) = Θ₁ (Kx q.1 * Ea) :=
      legFree_eq_self_of_mem_legsOnly hP
        (fun h1 => h1.elim (hnot hzu.symm hxu.symm) (hA₀ hru)) (Or.inl hu)
    have hPv : legFree κ (e₂ a) (Or.inl hv) (Θ₁ (Kx q.1 * Ea)) = Θ₁ (Kx q.1 * Ea) :=
      legFree_eq_self_of_mem_legsOnly hP
        (fun h1 => h1.elim (hnot hvz hvx) (hA₀ hrv)) (Or.inl hv)
    rw [hFapply, mul_assoc, ← mul_comm_of_mem_freeLegged hEaFree (Ku q.2), ← mul_assoc, hΘ₁,
      contract_mul_of_legFree_eq κ x (e a) hx ht _ hKux hKut, ← hΘ₁, mul_assoc, hΘ₂,
      contract_mul_of_legFree_eq_left κ u (e₂ a) hu hv hPu hPv]
  -- the link relators go to link relators at the colours of `P` and `Q`
  set N := ⨆ p ∈ P ∪ Q, linkRelators (k := k) κ (e p) with hN
  have hPQ' : ∀ p ∈ P, ∀ t ∈ insert a Q, e p ≠ e₂ t := by
    intro p hp t ht' hpt
    rcases Finset.mem_insert.mp ht' with rfl | htQ
    · exact hne hrv p hpt
    · have hta : t ≠ a := fun h0 => haQ (h0 ▸ htQ)
      rw [← hee₂ t hta] at hpt
      exact Finset.disjoint_left.mp hPQ hp (h.injective hpt ▸ htQ)
  have hQP' : ∀ q ∈ Q, ∀ t ∈ insert a P, e q ≠ e t := by
    intro q hq t ht' hqt
    obtain rfl := h.injective hqt
    rcases Finset.mem_insert.mp ht' with rfl | htP
    · exact haQ hq
    · exact Finset.disjoint_left.mp hPQ htP hq
  have hrel : ∀ d, F (component (degreePart k κ) d
        (kernel k κ (e' a) x hzx hx * kernel k κ (e' a) u hzu hu)
      - component (degreePart k κ) d
          (doublingSeries k κ x u hx hu (kernel k κ (e' a) x hzx hx))) ∈ N := by
    intro d
    set Fs := (insert a P).image e ∪ (insert a Q).image e₂ with hFs
    have hFsκ : ∀ s ∈ Fs, κ s = SiteKind.asterisk := by
      intro s hs
      rcases Finset.mem_union.mp hs with hs | hs <;> obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
      exacts [(he t).trans (hT t), (he₂ t).trans (hT t)]
    obtain ⟨π, hπ, hπfix⟩ := exists_proj_linkRelatorsAvoiding (k := k) κ Fs hFsκ
    set D := component (degreePart k κ) d
        (kernel k κ (e' a) x hzx hx * kernel k κ (e' a) u hzu hu)
      - component (degreePart k κ) d
          (doublingSeries k κ x u hx hu (kernel k κ (e' a) x hzx hx)) with hD
    have hDS : D ∈ legsOnly k κ {e' a, x, u} := by
      refine Submodule.sub_mem _ ?_ ?_
      · rw [component_mul]
        exact Submodule.sum_mem _ fun q _ => mul_mem_legsOnly
          (legsOnly_mono (by simp [Set.insert_subset_iff]) (hKxS q.1))
          (legsOnly_mono (by simp [Set.insert_subset_iff]) (hKuS q.2))
      · rw [component_doublingSeries]
        exact legsOnly_mono (by simp [Set.insert_subset_iff])
          (doubling_mem_legsOnly hx hu (hKxS d))
    have hπD : π D = D := hπfix D fun s hs => legFree_eq_self_of_mem_legsOnly hDS (by
      rcases Finset.mem_union.mp hs with hs | hs <;> obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
      · rintro (h1 | h1 | h1)
        exacts [hne hrz t h1, hne hrx t h1, hne hru t h1]
      · rintro (h1 | h1 | h1)
        exacts [hne₂ hr₂z t h1, hne₂ hr₂x t h1, hne₂ hr₂u t h1]) (Or.inl (hFsκ s hs))
    obtain ⟨R₁, hR₁, R₂, hR₂, hsum⟩ := Submodule.mem_sup.mp (hI d)
    rw [← hD] at hsum
    rw [← hπD, ← hsum, map_add, map_add]
    refine Submodule.add_mem _ ?_ ?_
    · have hxP : x ∉ P.image e := fun h0 => by
        obtain ⟨t, _, hte⟩ := Finset.mem_image.mp h0
        exact hne hrx t hte
      have htP : e a ∉ P.image e := fun h0 => by
        obtain ⟨t, htP', hte⟩ := Finset.mem_image.mp h0
        exact haP (h.injective hte ▸ htP')
      have hset : (insert (e a) ↑(P.image e) : Set S) = ↑((insert a P).image e) := by
        rw [Finset.image_insert, Finset.coe_insert]
      have hR : π R₁ ∈ linkRelatorsAvoiding (k := k) κ x (insert (e a) (↑(P.image e) : Set S)) :=
        linkRelatorsAvoiding_anti κ x (hset ▸ Finset.coe_subset.mpr Finset.subset_union_left)
          (hπ x R₁ hR₁)
      have hU : Ea ∈ legsOnly k κ (insert (e a) (↑(P.image e) : Set S)) := by
        rw [hset, Finset.coe_image]
        exact hEaS
      have hmem := contract_mul_mem_biSup_linkRelators κ hx ht htx.symm hxP htP hR hU
      have hle : (⨆ p ∈ P.image e, linkRelators (k := k) κ p)
          ≤ N.comap (Θ₂ ∘ₗ LinearMap.mulRight k Eb) := by
        refine iSup₂_le fun p hp R hR' => ?_
        obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hp
        refine Submodule.mem_iSup_of_mem p
          (Submodule.mem_iSup_of_mem (Finset.mem_union_left Q hp') ?_)
        refine contract_mem_linkRelators hu hv (hne hru p) (hne hrv p)
          (mul_legsOnly_mem_linkRelators (fun h0 => ?_) hR' hEbS)
        obtain ⟨t, ht', hte⟩ := h0
        exact hPQ' p hp' t ht' hte.symm
      exact hle hmem
    · have hcomm : F (π R₂) = Θ₁ (Θ₂ (π R₂ * Eb) * Ea) := by
        rw [hFapply, hΘ₁, ← contract_mul_of_legFree_eq κ x (e a) hx ht _ (hfB hx hr₂x)
            (hfB ht hr₂t), hΘ₂,
          ← contract_contract_comm κ hx ht hu hv hxu.symm hvx htu.symm htv.symm, mul_assoc,
          mul_comm_of_mem_freeLegged hEaFree Eb, ← mul_assoc,
          contract_mul_of_legFree_eq κ u (e₂ a) hu hv _ (hfA hu hru) (hfA hv hrv)]
      rw [hcomm]
      have huQ : u ∉ Q.image e₂ := fun h0 => by
        obtain ⟨t, _, hte⟩ := Finset.mem_image.mp h0
        exact hne₂ hr₂u t hte
      have hvQ : e₂ a ∉ Q.image e₂ := fun h0 => by
        obtain ⟨t, htQ', hte⟩ := Finset.mem_image.mp h0
        exact haQ (h₂.injective hte ▸ htQ')
      have hset : (insert (e₂ a) ↑(Q.image e₂) : Set S) = ↑((insert a Q).image e₂) := by
        rw [Finset.image_insert, Finset.coe_insert]
      have hR : π R₂ ∈ linkRelatorsAvoiding (k := k) κ u
          (insert (e₂ a) (↑(Q.image e₂) : Set S)) :=
        linkRelatorsAvoiding_anti κ u (hset ▸ Finset.coe_subset.mpr Finset.subset_union_right)
          (hπ u R₂ hR₂)
      have hU : Eb ∈ legsOnly k κ (insert (e₂ a) (↑(Q.image e₂) : Set S)) := by
        rw [hset, Finset.coe_image]
        exact hEbS
      have hmem := contract_mul_mem_biSup_linkRelators κ hu hv hvu.symm huQ hvQ hR hU
      have hle : (⨆ p ∈ Q.image e₂, linkRelators (k := k) κ p)
          ≤ N.comap (Θ₁ ∘ₗ LinearMap.mulRight k Ea) := by
        refine iSup₂_le fun p hp R hR' => ?_
        obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hp
        have hpa : p ≠ a := fun h0 => haQ (h0 ▸ hp')
        rw [← hee₂ p hpa] at hR'
        refine Submodule.mem_iSup_of_mem p
          (Submodule.mem_iSup_of_mem (Finset.mem_union_right P hp') ?_)
        refine contract_mem_linkRelators hx ht (hne hrx p) (fun h0 => hpa (h.injective h0))
          (mul_legsOnly_mem_linkRelators (fun h0 => ?_) hR' hEaS)
        obtain ⟨t, ht', hte⟩ := h0
        exact hQP' p hp' t ht' hte.symm
      exact hle hmem
  -- assembly
  have hadjA := contract_colourHom_mul κ x (e a) hx ht htx.symm (k := k)
  have hadjB := contract_colourHom_mul κ u (e₂ a) hu hv hvu.symm (k := k)
  have hstrA := contract_struts_mul_embedSites k κ κT κT' h h' he he' hzx hx (hT a) ha' hκT' rfl
    hee' hrx hrz
  have hstrB := contract_struts_mul_embedSites k κ κT κT' h₂ h' he₂ he' hzu hu (hT a) ha' hκT' rfl
    (fun s hs => (hee' s hs).trans (hee₂ s hs)) hr₂u hr₂z
  set M := NA + NB + NAB with hM
  have hsum := Submodule.sum_mem N fun d (_ : d ∈ Finset.range (M + 1)) => hrel d
  have hval : ∀ d, F (component (degreePart k κ) d
        (kernel k κ (e' a) x hzx hx * kernel k κ (e' a) u hzu hu)
      - component (degreePart k κ) d
          (doublingSeries k κ x u hx hu (kernel k κ (e' a) x hzx hx)))
      = ∑ q ∈ Finset.antidiagonal d, Θ₁ (Kx q.1 * Ea) * Θ₂ (Ku q.2 * Eb)
        - Θ₁ (Kx d * embedSites k κT κ h he (A * B)) := by
    intro d
    rw [map_sub, hprod, component_doublingSeries, hdouble]
  rw [Finset.sum_congr rfl fun d _ => hval d, Finset.sum_sub_distrib,
    Finset.sum_range_sum_antidiagonal_eq_sum_range_sum_range
      (fun i j => Θ₁ (Kx i * Ea) * Θ₂ (Ku j * Eb)) M
      (fun i j _ hij => by
        by_cases hi : NA < i
        · have h0 : Θ₁ (Kx i * Ea) = 0 := contraction_component_kernel_mul_eq_zero k κ κT κT' h h'
            he he' hzx hx (hT a) ha' hκT' Θ₁ hstrA hadjA htx.symm htz.symm hNA hi
          rw [h0, zero_mul]
        · have h0 : Θ₂ (Ku j * Eb) = 0 := contraction_component_kernel_mul_eq_zero k κ κT κT' h₂
            h' he₂ he' hzu hu (hT a) ha' hκT' Θ₂ hstrB hadjB hvu.symm hvz.symm hNB
            (d := j) (by omega)
          rw [h0, mul_zero]),
    ← Finset.sum_mul_sum, hΘ₁, hΘ₂, hKx, hKu, hEa, hEb,
    sum_contraction_component_kernel_mul k κ κT κT' h h' he he' hzx hx (hT a) ha' hκT'
      (contract κ x (e a) hx ht) hstrA hadjA htx.symm htz.symm
      (legsLE_mono k κT a (by omega : NA ≤ M) hNA),
    sum_contraction_component_kernel_mul k κ κT κT' h₂ h' he₂ he' hzu hu (hT a) ha' hκT'
      (contract κ u (e₂ a) hu hv) hstrB hadjB hvu.symm hvz.symm
      (legsLE_mono k κT a (by omega : NB ≤ M) hNB),
    sum_contraction_component_kernel_mul k κ κT κT' h h' he he' hzx hx (hT a) ha' hκT'
      (contract κ x (e a) hx ht) hstrA hadjA htx.symm htz.symm
      (legsLE_mono k κT a (by omega : NAB ≤ M) hNAB)] at hsum
  have hneg := Submodule.neg_mem N hsum
  rwa [neg_sub] at hneg

end TangleSpace

end Jacobi

end
