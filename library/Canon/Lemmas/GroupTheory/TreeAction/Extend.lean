import Canon.Lemmas.GroupTheory.TreeAction.FlatFibres
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.Group

/-!
# Extending homomorphisms along actions on trees

Let `G` be a subgroup of a group `P` acting on a tree, and `W` a connected set of vertices,
invariant under `G`, that each edge can be moved into and in which `P` identifies only what `G`
identifies. A homomorphism from `G` that is injective on the stabilisers of the vertices in `W`
then extends to `P`, once its target is enlarged: on a big set both the target and `P` act freely,
and the two free actions of each stabiliser are conjugate, so the sections of the resulting flat
family over the tree carry an action of `P` that restricts to the given one.

So an element of `G` that `G` does not kill in a quotient injective on these stabilisers is not
killed in `P` either.

## Main results

* `TreeAction.exists_extension`: the extension.
* `TreeAction.normalClosure_inf_le`: the normal closures in `P` and in `G` meet `G` alike.
-/

open MulAction SimpleGraph Cardinal

universe u v w

namespace TreeAction

/-- Two actions that are free, with sets of representatives of the same size, are isomorphic. -/
theorem exists_equivariant_equiv {H : Type u} {S : Type v} [Group H] (a b : H →* Equiv.Perm S)
    {R : Type v} (r r' : R → S)
    (hr : ∀ x, ∃! p : H × R, a p.1 (r p.2) = x) (hr' : ∀ x, ∃! p : H × R, b p.1 (r' p.2) = x) :
    ∃ e : Equiv.Perm S, ∀ h, e * b h = a h * e := by
  let ea : H × R ≃ S := Equiv.ofBijective (fun p => a p.1 (r p.2))
    (Function.bijective_iff_existsUnique _ |>.2 hr)
  let eb : H × R ≃ S := Equiv.ofBijective (fun p => b p.1 (r' p.2))
    (Function.bijective_iff_existsUnique _ |>.2 hr')
  refine ⟨eb.symm.trans ea, fun h => Equiv.ext fun x => ?_⟩
  obtain ⟨⟨k, i⟩, rfl⟩ := eb.surjective x
  have h1 : b h (eb (k, i)) = eb (h * k, i) := by simp [eb]
  simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, h1, Equiv.symm_apply_apply]
  simp [ea]

/-- A free action through a bijection `K × S ≃ S` has `|S|` orbits for each subgroup of `K`. -/
theorem exists_orbit_representatives {K H : Type u} [Group K] [Group H] {S : Type u} [Infinite S]
    (hK : Cardinal.mk K ≤ Cardinal.mk S) (e : K × S ≃ S) (j : H →* K) (hj : Function.Injective j) :
    ∃ r : S → S, ∀ x, ∃! p : H × S,
      (Equiv.permCongr e (Equiv.prodCongr (Equiv.mulLeft (j p.1)) (Equiv.refl S))) (r p.2) = x := by
  let Ω := orbitRel.Quotient j.range K
  have hne : Nonempty Ω := ⟨Quotient.mk'' 1⟩
  obtain ⟨σ⟩ : Nonempty (S ≃ Ω × S) := by
    refine Cardinal.eq.1 ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (Cardinal.mul_eq_right (aleph0_le_mk S)
      ((Cardinal.mk_le_of_surjective Quotient.mk''_surjective).trans hK) (mk_ne_zero Ω)).symm
  refine ⟨fun i => e ((σ i).1.out, (σ i).2), fun x => ?_⟩
  obtain ⟨⟨k, s⟩, rfl⟩ := e.surjective x
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_mulLeft, Equiv.refl_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  let ω : Ω := Quotient.mk'' k
  obtain ⟨⟨_, h, rfl⟩, hh⟩ := orbitRel_apply.1 (Quotient.exact' ω.out_eq'.symm)
  refine ⟨(h, σ.symm (ω, s)), ?_, ?_⟩
  · simp only [Equiv.apply_symm_apply, and_true]
    exact hh
  · rintro ⟨h', i⟩ ⟨h1, h2⟩
    have hω : (σ i).1 = ω := by
      rw [← (σ i).1.out_eq']
      exact (Quotient.sound' (orbitRel_apply.2 ⟨⟨j h', h', rfl⟩, h1⟩)).symm
    have hi : i = σ.symm (ω, s) := by
      rw [← hω, ← h2, Prod.mk.eta, σ.symm_apply_apply]
    refine Prod.ext (hj ?_) hi
    rw [hω] at h1
    exact mul_right_cancel (h1.trans hh.symm)

variable {P : Type u} [Group P] {V : Type w} [MulAction P V] {T : SimpleGraph V}
  (G : Subgroup P) (W : Set V) {Q : Type u} [Group Q]

/-- A homomorphism of `G` that is injective on the stabilisers in `W` extends to `P` after its
target is enlarged. -/
theorem exists_extension (hT : T.IsTree)
    (hadj : ∀ (p : P) ⦃x y⦄, T.Adj x y → T.Adj (p • x) (p • y))
    (hGW : ∀ g ∈ G, ∀ v ∈ W, g • v ∈ W) (hne : W.Nonempty) (hWc : (T.induce W).Preconnected)
    (hmove : ∀ ⦃x y⦄, T.Adj x y → ∃ p : P, p • x ∈ W ∧ p • y ∈ W)
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W → ∀ p : P, p • x ∈ W → p • y ∈ W → p ∈ G)
    (φ : G →* Q) (hφ : ∀ v ∈ W, ∀ g : G, g • v = v → φ g = 1 → g = 1) :
    ∃ (Q' : Type u) (_ : Group Q') (ι : Q →* Q') (Φ : P →* Q'),
      Function.Injective ι ∧ ∀ g : G, Φ g = ι (φ g) := by
  classical
  let S : Type u := ℕ × P × Q
  have hfit : ∀ (K : Type u) [Group K], Cardinal.mk K ≤ Cardinal.mk S →
      Nonempty (K × S ≃ S) := fun K _ hK => by
    refine Cardinal.eq.1 ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_eq_right (aleph0_le_mk S) hK (mk_ne_zero K)
  have hPS : Cardinal.mk P ≤ Cardinal.mk S := mk_le_of_injective (f := fun p : P => ((0, p, 1) : S))
    fun a b h => congrArg (fun s : S => s.2.1) h
  have hQS : Cardinal.mk Q ≤ Cardinal.mk S := mk_le_of_injective (f := fun q : Q => ((0, 1, q) : S))
    fun a b h => congrArg (fun s : S => s.2.2) h
  obtain ⟨eP⟩ := hfit P hPS
  obtain ⟨eQ⟩ := hfit Q hQS
  -- the two free actions
  let ψ : P →* Equiv.Perm S := MonoidHom.mk'
    (fun p => Equiv.permCongr eP (Equiv.prodCongr (Equiv.mulLeft p) (Equiv.refl S)))
    fun p q => Equiv.ext fun x => by simp [Prod.map_map, Function.comp_def]
  let ι : Q →* Equiv.Perm S := MonoidHom.mk'
    (fun p => Equiv.permCongr eQ (Equiv.prodCongr (Equiv.mulLeft p) (Equiv.refl S)))
    fun p q => Equiv.ext fun x => by simp [Prod.map_map, Function.comp_def]
  have hι : ∀ p x, ι p x = x → p = 1 := fun p x h => by
    obtain ⟨⟨k, s⟩, rfl⟩ := eQ.surjective x
    simpa [ι] using h
  -- at each vertex of `W` the two actions of its stabiliser are conjugate
  have hconj : ∀ v : W, ∃ e : Equiv.Perm S, ∀ g : stabilizer G (v : V),
      e * ψ (g : G) = ι (φ g) * e := by
    intro v
    obtain ⟨r, hr⟩ := exists_orbit_representatives hQS eQ (φ.comp (stabilizer G (v : V)).subtype)
      ((injective_iff_map_eq_one _).2 fun g hg => Subtype.ext (hφ v v.2 g g.2 hg))
    obtain ⟨r', hr'⟩ := exists_orbit_representatives hPS eP
      (G.subtype.comp (stabilizer G (v : V)).subtype)
      (Subtype.val_injective.comp Subtype.val_injective)
    exact exists_equivariant_equiv (ι.comp (φ.comp (stabilizer G (v : V)).subtype))
      (ψ.comp (G.subtype.comp (stabilizer G (v : V)).subtype)) r r' hr hr'
  let : MulAction G W :=
    { smul := fun g v => ⟨(g : P) • (v : V), hGW g g.2 v v.2⟩
      one_smul := fun v => Subtype.ext (one_smul P (v : V))
      mul_smul := fun g h v => Subtype.ext (mul_smul (g : P) h (v : V)) }
  choose e he using hconj
  -- conjugators chosen along the orbits
  obtain ⟨C, hC⟩ : ∃ C : W → Equiv.Perm S, ∀ (g : G) (v : W),
      C (g • v) = ι (φ g) * C v * (ψ g)⁻¹ := by
    let rep : W → W := fun v => (Quotient.mk'' v : orbitRel.Quotient G W).out
    have hrep : ∀ v, ∃ a : G, a • rep v = v := fun v => by
      obtain ⟨a, ha⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G W) v)
      exact ⟨a⁻¹, inv_smul_eq_iff.2 ha.symm⟩
    choose a ha using hrep
    refine ⟨fun v => ι (φ (a v)) * e (rep v) * (ψ (a v))⁻¹, fun g v => ?_⟩
    have hgv : rep (g • v) = rep v := congrArg Quotient.out
      (Quotient.sound' (orbitRel_apply.2 (mem_orbit v g)))
    have hs : (a (g • v))⁻¹ * (g * a v) ∈ stabilizer G (rep v : V) := by
      have h1 : ((a (g • v))⁻¹ * (g * a v)) • rep v = rep v := by
        rw [mul_smul, mul_smul, ha, inv_smul_eq_iff, ← hgv, ha]
      exact congrArg Subtype.val h1
    obtain ⟨c, hc, hc'⟩ : ∃ c : G, g * a v = a (g • v) * c ∧
        e (rep v) * ψ c = ι (φ c) * e (rep v) :=
      ⟨_, (mul_inv_cancel_left _ _).symm, he (rep v) ⟨_, hs⟩⟩
    simp only [hgv]
    calc ι (φ (a (g • v))) * e (rep v) * (ψ (a (g • v)))⁻¹
        = ι (φ (a (g • v))) * (e (rep v) * ψ c) * (ψ (a (g • v) * c : G))⁻¹ := by
          rw [Subgroup.coe_mul, map_mul]; group
      _ = ι (φ (g * a v)) * e (rep v) * (ψ (g * a v : G))⁻¹ := by
          rw [hc', hc]; simp only [map_mul, mul_assoc]
      _ = ι (φ g) * (ι (φ (a v)) * e (rep v) * (ψ (a v))⁻¹) * (ψ g)⁻¹ := by
          rw [Subgroup.coe_mul, map_mul, map_mul, map_mul]; group
  -- the flat family
  let τ : P → W → W → Equiv.Perm S := fun p x y => (ψ p)⁻¹ * ((C y)⁻¹ * C x) * ψ p
  have hτ : ∀ (x y : V), T.Adj x y → ∀ p q : P, ∀ (hpx : p • x ∈ W) (hpy : p • y ∈ W)
      (hqx : q • x ∈ W) (hqy : q • y ∈ W),
      τ p ⟨_, hpx⟩ ⟨_, hpy⟩ = τ q ⟨_, hqx⟩ ⟨_, hqy⟩ := by
    intro x y hxy p q hpx hpy hqx hqy
    have hg : q * p⁻¹ ∈ G := hW (hadj p hxy) hpx hpy _ (by simpa [mul_smul] using hqx)
      (by simpa [mul_smul] using hqy)
    have h1 : ∀ (z : V) (hz : p • z ∈ W) (hz' : q • z ∈ W),
        (⟨_, hz'⟩ : W) = (⟨_, hg⟩ : G) • (⟨_, hz⟩ : W) := fun z hz hz' => Subtype.ext (by
          show q • z = (q * p⁻¹) • p • z
          rw [mul_smul, inv_smul_smul])
    simp only [τ, h1 x hpx hqx, h1 y hpy hqy, hC, map_mul, map_inv]
    group
  let t : V → V → V × S → V × S := fun x y z =>
    (y, if h : ∃ p : P, p • x ∈ W ∧ p • y ∈ W then
      τ h.choose ⟨_, h.choose_spec.1⟩ ⟨_, h.choose_spec.2⟩ z.2 else z.2)
  have ht_eq : ∀ x y, T.Adj x y → ∀ (p : P) (hx : p • x ∈ W) (hy : p • y ∈ W) z,
      t x y (x, z) = (y, τ p ⟨_, hx⟩ ⟨_, hy⟩ z) := by
    intro x y hxy p hx hy z
    have h : ∃ p : P, p • x ∈ W ∧ p • y ∈ W := ⟨p, hx, hy⟩
    simp only [t, dif_pos h, hτ x y hxy h.choose p h.choose_spec.1 h.choose_spec.2 hx hy]
  have ht : ∀ x y, T.Adj x y → ∀ z : V × S, z.1 = x → (t x y z).1 = y ∧ t y x (t x y z) = z := by
    rintro x y hxy ⟨_, z⟩ rfl
    obtain ⟨p, hx, hy⟩ := hmove hxy
    rw [ht_eq _ _ hxy p hx hy, ht_eq _ _ hxy.symm p hy hx]
    refine ⟨rfl, Prod.ext rfl ?_⟩
    simp [τ]
  have hequiv : ∀ (p : P) x y z, T.Adj x y →
      t (p • x) (p • y) (p • x, ψ p z) = (p • y, ψ p (t x y (x, z)).2) := by
    intro p x y z hxy
    obtain ⟨q, hx, hy⟩ := hmove hxy
    rw [ht_eq _ _ hxy q hx hy, ht_eq _ _ (hadj p hxy) (q * p⁻¹)
      (by simpa [mul_smul] using hx) (by simpa [mul_smul] using hy)]
    simp [τ, mul_smul]
  -- the sections
  let X := {s : V → S // ∀ x y, T.Adj x y → t x y (x, s x) = (y, s y)}
  let act : P → X → X := fun p s => ⟨fun x => ψ p (s.1 (p⁻¹ • x)), fun x y hxy => by
    have := hequiv p (p⁻¹ • x) (p⁻¹ • y) (s.1 (p⁻¹ • x)) (hadj p⁻¹ hxy)
    rwa [smul_inv_smul, smul_inv_smul, s.2 _ _ (hadj p⁻¹ hxy)] at this⟩
  let : MulAction P X :=
    { smul := act
      one_smul := fun s => Subtype.ext <| funext fun x => by
        show ψ 1 (s.1 ((1 : P)⁻¹ • x)) = s.1 x
        simp
      mul_smul := fun p q s => Subtype.ext <| funext fun x => by
        show ψ (p * q) (s.1 ((p * q)⁻¹ • x)) = ψ p (ψ q (s.1 (q⁻¹ • p⁻¹ • x)))
        simp [mul_smul] }
  have hact : ∀ (p : P) (s : X) x, (p • s).1 x = ψ p (s.1 (p⁻¹ • x)) := fun _ _ _ => rfl
  obtain ⟨v₀, hv₀⟩ := hne
  -- the value of a section read in `W` does not depend on the vertex
  have hval : ∀ (s : X) (x : W), C x (s.1 x) = C ⟨v₀, hv₀⟩ (s.1 v₀) := by
    intro s x
    suffices ∀ (x y : W), (T.induce W).Walk x y → C x (s.1 x) = C y (s.1 y) from
      this x ⟨v₀, hv₀⟩ (hWc x ⟨v₀, hv₀⟩).some
    intro x y q
    induction q with
    | nil => rfl
    | @cons x y _ hxy q ih =>
      rw [← ih]
      have hxy' : T.Adj (x : V) (y : V) := hxy
      have h1 := s.2 _ _ hxy'
      have h2 := ht_eq _ _ hxy' 1 (by simp) (by simp) (s.1 x)
      have h3 := congrArg Prod.snd (h2.symm.trans h1)
      simp only [τ, map_one, one_smul, inv_one, one_mul, mul_one, Equiv.Perm.mul_apply] at h3
      rw [← h3, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  let ev : X → S := fun s => C ⟨v₀, hv₀⟩ (s.1 v₀)
  have hev : Function.Bijective ev := by
    refine ⟨fun s s' h => Subtype.ext (funext fun x => ?_), fun z => ?_⟩
    · exact congrArg Prod.snd (section_unique (t := t) hT.connected
        (s := fun x => (x, s.1 x)) (s' := fun x => (x, s'.1 x)) s.2 s'.2
        (Prod.ext rfl ((C _).injective h)) x)
    · obtain ⟨s, hs, hs', hflat⟩ := exists_section (π := Prod.fst) ht hT (r := v₀)
        (x := (v₀, (C ⟨v₀, hv₀⟩).symm z)) rfl
      have hs'' : ∀ x, ((x, (s x).2) : V × S) = s x := fun x => Prod.ext (hs' x).symm rfl
      exact ⟨⟨fun x => (s x).2, fun x y hxy => by rw [hs'', hflat x y hxy, hs'']⟩,
        by simp [ev, hs]⟩
  let eX : X ≃ S := Equiv.ofBijective ev hev
  refine ⟨Equiv.Perm S, inferInstance, ι,
    MonoidHom.mk' (fun p => Equiv.permCongr eX (MulAction.toPerm p))
      (fun p q => Equiv.ext fun z => by simp [mul_smul]),
    (injective_iff_map_eq_one _).2 fun q hq => hι q (eQ (1, (0, 1, 1)))
      (by rw [hq]; rfl), fun g => Equiv.ext fun z => ?_⟩
  obtain ⟨s, rfl⟩ := eX.surjective z
  simp only [MonoidHom.mk'_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    MulAction.toPerm_apply]
  show C ⟨v₀, hv₀⟩ (((g : P) • s).1 v₀) = ι (φ g) (ev s)
  rw [← hval _ (g • ⟨v₀, hv₀⟩), hC]
  simp [ev, hact, show ((g • (⟨v₀, hv₀⟩ : W) : W) : V) = (g : P) • v₀ from rfl]

/-- If a quotient of `G` is injective on the stabilisers in `W`, the normal closure in `P` of a set
in `G` meets `G` in its normal closure in `G`. -/
theorem normalClosure_inf_le (hT : T.IsTree)
    (hadj : ∀ (p : P) ⦃x y⦄, T.Adj x y → T.Adj (p • x) (p • y))
    (hGW : ∀ g ∈ G, ∀ v ∈ W, g • v ∈ W) (hne : W.Nonempty) (hWc : (T.induce W).Preconnected)
    (hmove : ∀ ⦃x y⦄, T.Adj x y → ∃ p : P, p • x ∈ W ∧ p • y ∈ W)
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W → ∀ p : P, p • x ∈ W → p • y ∈ W → p ∈ G)
    (R : Set G) (hR : ∀ v ∈ W, ∀ g : G, g • v = v → g ∈ Subgroup.normalClosure R → g = 1)
    {g : G} (hg : (g : P) ∈ Subgroup.normalClosure (Subtype.val '' R)) :
    g ∈ Subgroup.normalClosure R := by
  obtain ⟨Q', _, ι, Φ, hι, hΦ⟩ := exists_extension G W hT hadj hGW hne hWc hmove hW
    (QuotientGroup.mk' (Subgroup.normalClosure R))
    fun v hv g hgv h => hR v hv g hgv ((QuotientGroup.eq_one_iff g).1 h)
  have hker : Subgroup.normalClosure (Subtype.val '' R) ≤ Φ.ker :=
    Subgroup.normalClosure_le_normal (Set.image_subset_iff.2 fun r hr => by
      show Φ r = 1
      rw [hΦ, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff r).2
        (Subgroup.subset_normalClosure hr), map_one])
  have h1 := MonoidHom.mem_ker.1 (hker hg)
  rw [hΦ, ← map_one ι] at h1
  exact (QuotientGroup.eq_one_iff g).1 (hι h1)

end TreeAction
