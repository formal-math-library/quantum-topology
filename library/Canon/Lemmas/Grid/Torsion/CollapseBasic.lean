/-
The marked variables of a collapsed grid complex and quasi-isomorphisms of such complexes.
-/
import Canon.Lemmas.Grid.Torsion.Collapse

/-!
# Basic properties of the collapsed complex

The relations `U_(m t) = U_(m 0)` are the kernel of the map that merges the exponents of the
marked columns.  Hence, for a further column `j`, the sum `U_j + U_(m a)` is injective modulo
these relations, and by the five lemma, one mark after another, a chain map commuting with the
marked variables that is a quasi-isomorphism of the free complexes is one of the collapsed
complexes.

## Main results

* `Grid.Diagram.mem_collapseRel_of_mulVar_add_mem`: the injectivity.
* `Grid.Diagram.collapseRel_eq_sup_last`, `Grid.Diagram.collapseRel_eq_of_range_eq`: the relations
  of a longer marking, and their dependence on the set of marks alone.
* `Grid.Diagram.bijective_of_isInduced`: quasi-isomorphisms induce bijections.
-/

open MonomialGenerators

namespace SubquotientHomology

variable {k C C' : Type*} [Ring k] [AddCommGroup C] [Module k C] [AddCommGroup C'] [Module k C']
  {d U : C →ₗ[k] C} {d' U' : C' →ₗ[k] C'} {φ : C →ₗ[k] C'} {R : Submodule k C}
  {R' : Submodule k C'}

/-- **The five lemma for one relation.**  If a chain map is a quasi-isomorphism modulo stable
submodules, it is one after adding to them the images of chain maps that are injective modulo
them and that it intertwines. -/
theorem quasiIsoModulo_sup_range (hdd : ∀ c, d (d c) = 0) (hd'd' : ∀ c, d' (d' c) = 0)
    (hdR : ∀ r ∈ R, d r ∈ R) (hd'R' : ∀ r ∈ R', d' r ∈ R')
    (hUR : ∀ r ∈ R, U r ∈ R) (hU'R' : ∀ r ∈ R', U' r ∈ R')
    (hUd : ∀ c, U (d c) = d (U c)) (hU'd' : ∀ c, U' (d' c) = d' (U' c))
    (hU : ∀ c, U c ∈ R → c ∈ R) (hU' : ∀ c, U' c ∈ R' → c ∈ R')
    (hφd : ∀ c, φ (d c) = d' (φ c)) (hφR : ∀ r ∈ R, φ r ∈ R')
    (hφU : ∀ c, φ (U c) = U' (φ c))
    (hinj : ∀ c, d c ∈ R → φ c ∈ LinearMap.range d' ⊔ R' → c ∈ LinearMap.range d ⊔ R)
    (hsurj : ∀ c', d' c' ∈ R' → ∃ c, d c ∈ R ∧ c' - φ c ∈ LinearMap.range d' ⊔ R') :
    (∀ c, d c ∈ R ⊔ LinearMap.range U →
      φ c ∈ LinearMap.range d' ⊔ (R' ⊔ LinearMap.range U') →
        c ∈ LinearMap.range d ⊔ (R ⊔ LinearMap.range U)) ∧
    ∀ c', d' c' ∈ R' ⊔ LinearMap.range U' → ∃ c, d c ∈ R ⊔ LinearMap.range U ∧
      c' - φ c ∈ LinearMap.range d' ⊔ (R' ⊔ LinearMap.range U') := by
  constructor
  · intro c hc hφc
    obtain ⟨r, hr, _, ⟨b, rfl⟩, hb⟩ := Submodule.mem_sup.1 hc
    obtain ⟨_, ⟨a, rfl⟩, s, hs, hsum⟩ := Submodule.mem_sup.1 hφc
    obtain ⟨r', hr', _, ⟨f, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hs
    have hdb : d b ∈ R := hU _ <| by
      have h : d r + d (U b) = 0 := by rw [← map_add, hb, hdd]
      rw [hUd, eq_neg_of_add_eq_zero_right h]
      exact neg_mem (hdR r hr)
    have hρ : φ b - d' f ∈ R' := hU' _ <| by
      have h : U' (φ b - d' f) = d' r' - φ r := by
        have h1 : φ r + U' (φ b) = d' r' + d' (U' f) := by
          rw [← hφU, ← map_add, hb, hφd, ← hsum, map_add, hd'd', zero_add, map_add]
        rw [map_sub, hU'd', sub_eq_sub_iff_add_eq_add, add_comm (U' (φ b)), h1]
      rw [h]
      exact sub_mem (hd'R' _ hr') (hφR r hr)
    have hb' : b ∈ LinearMap.range d ⊔ R := hinj b hdb <| by
      rw [← add_sub_cancel (d' f) (φ b)]
      exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self d' f))
        (Submodule.mem_sup_right hρ)
    obtain ⟨_, ⟨e, rfl⟩, r₀, hr₀, rfl⟩ := Submodule.mem_sup.1 hb'
    have hg : d' (f - φ e) ∈ R' := by
      rw [map_sub, ← hφd, show d' f - φ (d e) = φ r₀ - (φ (d e + r₀) - d' f) by
        rw [map_add]; abel]
      exact sub_mem (hφR _ hr₀) hρ
    obtain ⟨h, hdh, hh⟩ := hsurj _ hg
    obtain ⟨_, ⟨u, rfl⟩, r'', hr'', hu⟩ := Submodule.mem_sup.1 hh
    have hc₁ : c - U (e + h) ∈ LinearMap.range d ⊔ R := by
      refine hinj _ ?_ ?_
      · rw [map_sub, ← hb, ← hUd, show r + U (d e + r₀) - U (d (e + h)) = r + U r₀ - U (d h) by
          simp only [map_add]; abel]
        exact sub_mem (add_mem hr (hUR _ hr₀)) (hUR _ hdh)
      · rw [map_sub, hφU, ← hsum, show d' a + (r' + U' f) - U' (φ (e + h)) =
            d' (a + U' u) + (r' + U' r'') by
          rw [map_add d', ← hU'd', ← add_assoc, add_sub_assoc, ← map_sub,
            show f - φ (e + h) = d' u + r'' by rw [hu, map_add]; abel, map_add]
          abel]
        exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self d' _))
          (Submodule.mem_sup_right (add_mem hr' (hU'R' _ hr'')))
    rw [← sub_add_cancel c (U (e + h))]
    exact add_mem (SetLike.le_def.1 (sup_le_sup_left le_sup_left _) hc₁)
      (Submodule.mem_sup_right (Submodule.mem_sup_right (LinearMap.mem_range_self U _)))
  · intro c' hc'
    obtain ⟨r', hr', _, ⟨b', rfl⟩, hb'⟩ := Submodule.mem_sup.1 hc'
    have hdb : d' b' ∈ R' := hU' _ <| by
      have h : d' r' + d' (U' b') = 0 := by rw [← map_add, hb', hd'd']
      rw [hU'd', eq_neg_of_add_eq_zero_right h]
      exact neg_mem (hd'R' r' hr')
    obtain ⟨b, hdb₁, hb₁⟩ := hsurj b' hdb
    obtain ⟨_, ⟨u, rfl⟩, r₁, hr₁, hu⟩ := Submodule.mem_sup.1 hb₁
    have hφb : φ b = b' - (d' u + r₁) := by rw [hu, sub_sub_cancel]
    have hUb : U b ∈ LinearMap.range d ⊔ R := by
      refine hinj _ (by rw [← hUd]; exact hUR _ hdb₁) ?_
      rw [hφU, hφb, map_sub, map_add, show U' b' - (U' (d' u) + U' r₁) =
          d' (c' - U' u) + (-r' - U' r₁) by
        rw [map_sub d', ← hU'd', ← hb']; abel]
      exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self d' _))
        (Submodule.mem_sup_right (sub_mem (neg_mem hr') (hU'R' _ hr₁)))
    obtain ⟨_, ⟨c₀, rfl⟩, r₀, hr₀, hc₀⟩ := Submodule.mem_sup.1 hUb
    have hg : d' (c' - U' u - φ c₀) ∈ R' := by
      rw [map_sub, map_sub, ← hU'd', ← hφd, eq_sub_of_add_eq hc₀, map_sub, hφU, hφb, map_sub,
        map_add, ← hb', show r' + U' b' - U' (d' u) - (U' b' - (U' (d' u) + U' r₁) - φ r₀) =
          r' + U' r₁ + φ r₀ by abel]
      exact add_mem (add_mem hr' (hU'R' _ hr₁)) (hφR _ hr₀)
    obtain ⟨c₁, hdc₁, hc₁⟩ := hsurj _ hg
    refine ⟨c₀ + c₁, ?_, ?_⟩
    · rw [map_add, eq_sub_of_add_eq hc₀, sub_add]
      exact sub_mem (Submodule.mem_sup_right (LinearMap.mem_range_self U b))
        (Submodule.mem_sup_left (sub_mem hr₀ hdc₁))
    · rw [map_add, show c' - (φ c₀ + φ c₁) = c' - U' u - φ c₀ - φ c₁ + U' u by abel]
      exact add_mem (SetLike.le_def.1 (sup_le_sup_left le_sup_left _) hc₁)
        (Submodule.mem_sup_right (Submodule.mem_sup_right (LinearMap.mem_range_self U' u)))

end SubquotientHomology

namespace Grid

namespace Diagram

variable {n n' l : ℕ}

/-- The sum of two marked variables takes its values in the relations. -/
theorem mulVar_add_mulVar_mem_collapseRel (m : Fin (l + 1) → Fin n) (a b : Fin (l + 1))
    (z : Gens n) :
    mulVar (ZMod 2) _ (m a) z + mulVar (ZMod 2) _ (m b) z ∈ collapseRel m := by
  have h : ∀ t, mulVar (ZMod 2) _ (m t) z + mulVar (ZMod 2) _ (m 0) z ∈ collapseRel m :=
    fun t => Submodule.mem_iSup_of_mem t ⟨z, rfl⟩
  have h2 := add_mem (h a) (h b)
  rwa [add_add_add_comm, ZModModule.add_self, add_zero] at h2

/-- The relations depend on the set of marked columns alone. -/
theorem collapseRel_eq_of_range_eq {l' : ℕ} {m : Fin (l + 1) → Fin n}
    {m' : Fin (l' + 1) → Fin n} (h : Set.range m = Set.range m') :
    collapseRel m = collapseRel m' := by
  have key : ∀ {p q : ℕ} {f : Fin (p + 1) → Fin n} {g : Fin (q + 1) → Fin n},
      Set.range f ⊆ Set.range g → collapseRel f ≤ collapseRel g := by
    intro p q f g hfg
    refine iSup_le fun t => ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, ha⟩ := hfg ⟨t, rfl⟩
    obtain ⟨b, hb⟩ := hfg ⟨0, rfl⟩
    rw [LinearMap.add_apply, ← ha, ← hb]
    exact mulVar_add_mulVar_mem_collapseRel g a b z
  exact le_antisymm (key h.subset) (key h.superset)

/-- The relations of a marking are those of the marks but the last, and the last one. -/
theorem collapseRel_eq_sup_last (m : Fin (l + 1 + 1) → Fin n) :
    collapseRel m = collapseRel (m ∘ Fin.castSucc) ⊔
      LinearMap.range (mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m (Fin.last (l + 1))) +
        mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m 0)) := by
  refine le_antisymm (iSup_le fun t => ?_) (sup_le (iSup_le fun t => ?_) ?_)
  · induction t using Fin.lastCases with
    | last => exact le_sup_right
    | cast t => exact le_sup_of_le_left (le_iSup_of_le t le_rfl)
  · exact le_iSup_of_le (Fin.castSucc t) le_rfl
  · exact le_iSup_of_le (Fin.last (l + 1)) le_rfl

/-- Two different variables agree on zero only. -/
theorem eq_zero_of_mulVar_eq {i j : Fin n} (hij : i ≠ j) (y : Gens n)
    (h : mulVar (ZMod 2) _ j y = mulVar (ZMod 2) _ i y) : y = 0 := by
  by_contra hy
  obtain ⟨g, hg, hmax⟩ :=
    Finset.exists_max_image y.support (fun g => g.2 j) (Finsupp.support_nonempty_iff.2 hy)
  have h1 : mulVar (ZMod 2) _ i y (g.1, g.2 + Pi.single j 1) ≠ 0 := by
    rw [← h, mulVar_apply_add]
    exact Finsupp.mem_support_iff.1 hg
  have hi : g.2 i ≠ 0 := fun h0 => h1 (mulVar_apply_of_eq_zero i y _ (by
    simp [h0, hij]))
  have he : (g.1, g.2 + Pi.single j 1) =
      (g.1, (g.2 + Pi.single j 1 - Pi.single i 1) + Pi.single i 1) := by
    refine Prod.ext rfl (funext fun c => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> subst_vars <;> omega
  rw [he] at h1
  erw [mulVar_apply_add i y (g.1, g.2 + Pi.single j 1 - Pi.single i 1)] at h1
  have h2 := hmax _ (Finsupp.mem_support_iff.2 h1)
  simp [hij.symm] at h2

/-- The relations of marked columns are the kernel of a map that carries every marked variable to
the first one and every other variable to itself. -/
theorem exists_collapseMerge (m : Fin (l + 1) → Fin n) :
    ∃ P : Gens n →ₗ[ZMod 2] Gens n, LinearMap.ker P = collapseRel m ∧
      (∀ t z, P (mulVar (ZMod 2) _ (m t) z) = mulVar (ZMod 2) _ (m 0) (P z)) ∧
      ∀ j, (∀ t, m t ≠ j) → ∀ z, P (mulVar (ZMod 2) _ j z) = mulVar (ZMod 2) _ j (P z) := by
  classical
  let σ : Fin n → Fin n := fun j => if ∃ t, m t = j then m 0 else j
  let p : Equiv.Perm (Fin n) × (Fin n → ℕ) → Equiv.Perm (Fin n) × (Fin n → ℕ) :=
    fun g => (g.1, ∑ i, Pi.single (σ i) (g.2 i))
  have hp : ∀ (x : Equiv.Perm (Fin n)) (a : Fin n → ℕ) (j : Fin n),
      p (x, a + Pi.single j 1) = (x, (p (x, a)).2 + Pi.single (σ j) 1) := by
    intro x a j
    refine Prod.ext rfl ?_
    simp only [p, Pi.add_apply, Pi.single_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hcomm : ∀ j z, Finsupp.lmapDomain (ZMod 2) (ZMod 2) p (mulVar (ZMod 2) _ j z) =
      mulVar (ZMod 2) _ (σ j) (Finsupp.lmapDomain (ZMod 2) (ZMod 2) p z) := by
    intro j z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single g c =>
      simp only [mulVar_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [hp]
  have hσ : ∀ t, σ (m t) = m 0 := fun t => if_pos ⟨t, rfl⟩
  have hfix : ∀ j, (∀ t, m t ≠ j) → σ j = j := fun j hj => if_neg fun ⟨t, ht⟩ => hj t ht
  refine ⟨Finsupp.lmapDomain (ZMod 2) (ZMod 2) p, le_antisymm ?_ ?_,
    fun t z => by rw [hcomm, hσ], fun j hj z => by rw [hcomm, hfix j hj]⟩
  · have hstep : ∀ (N : ℕ) (g : Equiv.Perm (Fin n) × (Fin n → ℕ)),
        ∑ i with σ i ≠ i, g.2 i = N →
          (Submodule.Quotient.mk (Finsupp.single g (1 : ZMod 2)) : Gens n ⧸ collapseRel m) =
            Submodule.Quotient.mk (Finsupp.single (p g) 1) := by
      intro N
      induction N with
      | zero =>
        intro g hg
        rw [Finset.sum_eq_zero_iff] at hg
        congr 2
        refine Prod.ext rfl ?_
        conv_lhs => rw [← Finset.univ_sum_single g.2]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : σ i = i
        · rw [hi]
        · simp [hg i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)]
      | succ N ih =>
        intro g hg
        obtain ⟨i, hi, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hg]; omega)
        have hiσ : σ i ≠ i := (Finset.mem_filter.1 hi).2
        obtain ⟨t, rfl⟩ : ∃ t, m t = i := by
          by_contra h
          exact hiσ (if_neg h)
        set a : Fin n → ℕ := g.2 - Pi.single (m t) 1 with ha
        have hga : g = (g.1, a + Pi.single (m t) 1) := by
          refine Prod.ext rfl (funext fun c => ?_)
          simp only [ha, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
          split_ifs with hc
          · subst hc; omega
          · omega
        have hq : ∑ i with σ i ≠ i, (a + Pi.single (m 0) 1 : Fin n → ℕ) i = N := by
          rw [hga] at hg
          simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] at hg ⊢
          rw [if_pos hi] at hg
          rw [if_neg (by simp [hσ])]
          omega
        have hrel : (Submodule.Quotient.mk (Finsupp.single g (1 : ZMod 2)) :
            Gens n ⧸ collapseRel m) =
              Submodule.Quotient.mk (Finsupp.single (g.1, a + Pi.single (m 0) 1) 1) := by
          rw [Submodule.Quotient.eq]
          refine Submodule.mem_iSup_of_mem t ⟨Finsupp.single (g.1, a) 1, ?_⟩
          conv_rhs => rw [hga]
          rw [LinearMap.add_apply, mulVar_single, mulVar_single, sub_eq_add_neg,
            ← Finsupp.single_neg, CharTwo.neg_eq]
        rw [hrel, ih (g.1, a + Pi.single (m 0) 1) hq]
        have hpp : p (g.1, a + Pi.single (m 0) 1) = p g := by
          conv_rhs => rw [hga]
          rw [hp, hp, hσ, hσ]
        rw [hpp]
    intro z hz
    rw [← Submodule.Quotient.mk_eq_zero]
    have hall : (collapseRel m).mkQ = (collapseRel m).mkQ ∘ₗ
        Finsupp.lmapDomain (ZMod 2) (ZMod 2) p := by
      ext g
      simpa using hstep _ g rfl
    rw [← Submodule.mkQ_apply, hall, LinearMap.comp_apply, LinearMap.mem_ker.1 hz, map_zero]
  · refine iSup_le fun t => ?_
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.add_apply, map_add, hcomm, hcomm, hσ, hσ,
      ZModModule.add_self]

/-- **Injectivity modulo the relations.**  For a column `j` that is not marked the sum of its
variable and a marked one is injective modulo the relations of the marks. -/
theorem mem_collapseRel_of_mulVar_add_mem {m : Fin (l + 1) → Fin n} {j : Fin n}
    (hj : ∀ t, m t ≠ j) (a : Fin (l + 1)) {z : Gens n}
    (h : mulVar (ZMod 2) _ j z + mulVar (ZMod 2) _ (m a) z ∈ collapseRel m) :
    z ∈ collapseRel m := by
  obtain ⟨P, hker, hmark, hother⟩ := exists_collapseMerge m
  rw [← hker, LinearMap.mem_ker] at h ⊢
  rw [map_add, hother j hj, hmark a] at h
  exact eq_zero_of_mulVar_eq (hj 0) _ (by
    rwa [← ZModModule.sub_eq_add, sub_eq_zero] at h)

/-- A chain map that commutes with the marked variables and is a quasi-isomorphism of the free
complexes is one modulo the relations of the marks. -/
theorem quasiIso_collapseRel {G : Diagram n} {G' : Diagram n'} {m : Fin (l + 1) → Fin n}
    {m' : Fin (l + 1) → Fin n'} (hm : Function.Injective m) (hm' : Function.Injective m')
    (φ : Gens n →ₗ[ZMod 2] Gens n')
    (hU : ∀ t, φ ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) =
      mulVar (ZMod 2) (Equiv.Perm (Fin n')) (m' t) ∘ₗ φ)
    (hd : φ ∘ₗ G.countOp (ZMod 2) ∅ 0 = G'.countOp (ZMod 2) ∅ 0 ∘ₗ φ)
    (hinj : ∀ c, G.countOp (ZMod 2) ∅ 0 c = 0 →
      φ c ∈ LinearMap.range (G'.countOp (ZMod 2) ∅ 0) →
        c ∈ LinearMap.range (G.countOp (ZMod 2) ∅ 0))
    (hsurj : ∀ c', G'.countOp (ZMod 2) ∅ 0 c' = 0 → ∃ c, G.countOp (ZMod 2) ∅ 0 c = 0 ∧
      c' - φ c ∈ LinearMap.range (G'.countOp (ZMod 2) ∅ 0)) :
    (∀ c, G.countOp (ZMod 2) ∅ 0 c ∈ collapseRel m →
      φ c ∈ LinearMap.range (G'.countOp (ZMod 2) ∅ 0) ⊔ collapseRel m' →
        c ∈ LinearMap.range (G.countOp (ZMod 2) ∅ 0) ⊔ collapseRel m) ∧
    ∀ c', G'.countOp (ZMod 2) ∅ 0 c' ∈ collapseRel m' →
      ∃ c, G.countOp (ZMod 2) ∅ 0 c ∈ collapseRel m ∧
        c' - φ c ∈ LinearMap.range (G'.countOp (ZMod 2) ∅ 0) ⊔ collapseRel m' := by
  induction l with
  | zero =>
    have hbot : ∀ {N : ℕ} (q : Fin 1 → Fin N), collapseRel q = ⊥ := fun q =>
      iSup_eq_bot.2 fun t => by
        rw [Fin.eq_zero t, LinearMap.range_eq_bot]
        exact LinearMap.ext fun z => ZModModule.add_self _
    rw [hbot, hbot]
    simpa only [Submodule.mem_bot, sup_bot_eq] using And.intro hinj hsurj
  | succ l ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (m := m ∘ Fin.castSucc) (m' := m' ∘ Fin.castSucc)
      (hm.comp (Fin.castSucc_injective _)) (hm'.comp (Fin.castSucc_injective _))
      (fun t => hU t.castSucc)
    have hV : ∀ (N : ℕ) (i j : Fin N) (z : Gens N), mulVar (ZMod 2) _ i (mulVar (ZMod 2) _ j z) =
        mulVar (ZMod 2) _ j (mulVar (ZMod 2) _ i z) := fun N i j z => by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single g c => simp only [mulVar_single, add_right_comm]
    have hstable : ∀ (N : ℕ) (q : Fin (l + 1) → Fin N) (i j : Fin N), ∀ r ∈ collapseRel q,
        (mulVar (ZMod 2) (Equiv.Perm (Fin N)) i + mulVar (ZMod 2) (Equiv.Perm (Fin N)) j) r ∈
          collapseRel q := fun N q i j r hr =>
      collapseRel_le_comap _ (fun t => LinearMap.ext fun z => by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, hV N _ (q t)]) hr
    have hnot : ∀ {N : ℕ} {q : Fin (l + 1 + 1) → Fin N}, Function.Injective q →
        ∀ z : Gens N, (mulVar (ZMod 2) (Equiv.Perm (Fin N)) (q (Fin.last (l + 1))) +
          mulVar (ZMod 2) (Equiv.Perm (Fin N)) (q 0)) z ∈
          collapseRel (q ∘ Fin.castSucc) → z ∈ collapseRel (q ∘ Fin.castSucc) := fun {N q} hq z hz =>
      mem_collapseRel_of_mulVar_add_mem (fun t h => Fin.castSucc_ne_last t (hq h)) 0 hz
    rw [collapseRel_eq_sup_last, collapseRel_eq_sup_last]
    exact SubquotientHomology.quasiIsoModulo_sup_range
      (fun c => LinearMap.congr_fun (G.countOp_zero_comp_self ∅) c)
      (fun c => LinearMap.congr_fun (G'.countOp_zero_comp_self ∅) c)
      (fun r hr => G.collapseRel_le_comap_countOp _ 0 hr)
      (fun r hr => G'.collapseRel_le_comap_countOp _ 0 hr)
      (hstable _ _ _ _) (hstable _ _ _ _)
      (fun c => by
        simp only [LinearMap.add_apply, map_add]
        exact congrArg₂ (· + ·) (LinearMap.congr_fun (G.mulVar_comp_countOp ∅ 0 _) c)
          (LinearMap.congr_fun (G.mulVar_comp_countOp ∅ 0 _) c))
      (fun c => by
        simp only [LinearMap.add_apply, map_add]
        exact congrArg₂ (· + ·) (LinearMap.congr_fun (G'.mulVar_comp_countOp ∅ 0 _) c)
          (LinearMap.congr_fun (G'.mulVar_comp_countOp ∅ 0 _) c))
      (hnot hm) (hnot hm') (fun c => LinearMap.congr_fun hd c)
      (fun r hr => collapseRel_le_comap φ (fun t => hU (Fin.castSucc t)) hr)
      (fun c => by
        simp only [LinearMap.add_apply, map_add]
        exact congrArg₂ (· + ·) (LinearMap.congr_fun (hU _) c) (LinearMap.congr_fun (hU 0) c))
      ih₁ ih₂

/-- **A quasi-isomorphism induces a bijection.**  A chain map that commutes with the marked
variables and is a quasi-isomorphism of the free complexes induces a bijection of the collapsed
homologies. -/
theorem bijective_of_isInduced {G : Diagram n} {G' : Diagram n'} {m : Fin (l + 1) → Fin n}
    {m' : Fin (l + 1) → Fin n'} (hm : Function.Injective m) (hm' : Function.Injective m')
    (φ : Gens n →ₗ[ZMod 2] Gens n')
    (hU : ∀ t, φ ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) =
      mulVar (ZMod 2) (Equiv.Perm (Fin n')) (m' t) ∘ₗ φ)
    (hd : φ ∘ₗ G.countOp (ZMod 2) ∅ 0 = G'.countOp (ZMod 2) ∅ 0 ∘ₗ φ)
    (hinj : ∀ c, G.countOp (ZMod 2) ∅ 0 c = 0 →
      φ c ∈ LinearMap.range (G'.countOp (ZMod 2) ∅ 0) →
        c ∈ LinearMap.range (G.countOp (ZMod 2) ∅ 0))
    (hsurj : ∀ c', G'.countOp (ZMod 2) ∅ 0 c' = 0 → ∃ c, G.countOp (ZMod 2) ∅ 0 c = 0 ∧
      c' - φ c ∈ LinearMap.range (G'.countOp (ZMod 2) ∅ 0))
    {F : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m'}
    (hF : IsInduced G m G' m' φ F) : Function.Bijective F := by
  obtain ⟨hi, hs⟩ := quasiIso_collapseRel hm hm' φ hU hd hinj hsurj
  have mem_iff : ∀ {N : ℕ} (D : Diagram N) (q : Fin (l + 1) → Fin N) (z : Gens N),
      (Submodule.Quotient.mk z ∈ LinearMap.range (D.collapsedBoundary q) ↔
        z ∈ LinearMap.range (D.countOp (ZMod 2) ∅ 0) ⊔ collapseRel q) := by
    intro N D q z
    constructor
    · rintro ⟨y, hy⟩
      induction y using Submodule.Quotient.induction_on with
      | _ y =>
        rw [collapsedBoundary, Submodule.mapQ_apply] at hy
        rw [← add_sub_cancel (D.countOp (ZMod 2) ∅ 0 y) z]
        exact add_mem (Submodule.mem_sup_left ⟨y, rfl⟩)
          (Submodule.mem_sup_right ((Submodule.Quotient.eq _).1 hy.symm))
    · intro h
      obtain ⟨_, ⟨y, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 h
      refine ⟨Submodule.Quotient.mk y, ?_⟩
      rw [collapsedBoundary, Submodule.mapQ_apply, Submodule.Quotient.eq]
      simpa using neg_mem hr
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨x, hxc⟩ := x
      induction x using Submodule.Quotient.induction_on with
      | _ z =>
        obtain ⟨hz', hFz⟩ := hF z hxc
        rw [hx, eq_comm, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
          Submodule.coe_subtype, mem_iff] at hFz
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype, mem_iff]
        exact hi z ((Submodule.Quotient.mk_eq_zero _).1 hxc) hFz
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      obtain ⟨y, hyc⟩ := y
      induction y using Submodule.Quotient.induction_on with
      | _ z' =>
        obtain ⟨z, hz, hzz⟩ := hs z' ((Submodule.Quotient.mk_eq_zero _).1 hyc)
        have hzc : G.collapsedBoundary m (Submodule.Quotient.mk z) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).2 hz
        obtain ⟨hz', hFz⟩ := hF z hzc
        refine ⟨Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hzc⟩, ?_⟩
        rw [hFz, eq_comm, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype]
        change Submodule.Quotient.mk z' - Submodule.Quotient.mk (φ z) ∈ _
        rw [← Submodule.Quotient.mk_sub, mem_iff]
        exact hzz

end Diagram

end Grid
