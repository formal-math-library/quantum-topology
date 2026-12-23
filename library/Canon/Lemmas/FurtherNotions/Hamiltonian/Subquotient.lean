/-
Subquotients of Hamiltonian algebras.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Exists

/-!
# Subquotients of Hamiltonian algebras

A stable subalgebra of a Hamiltonian algebra, closed under the bracket, has a quotient by the trace
of a stable ideal which is again a Hamiltonian algebra for the same groups.

## Main definitions

* `FurtherNotions.Hamiltonian.IsSubquotient`: a quotient of a subalgebra of a Hamiltonian algebra.

## Main results

* `FurtherNotions.Hamiltonian.IsSubquotient.exists_algEquiv`,
  `FurtherNotions.Hamiltonian.IsSubquotient.isomorphic`: uniqueness.
* `FurtherNotions.Hamiltonian.exists_isSubquotient`: existence.
-/

noncomputable section

open RightComodule

namespace FurtherNotions.Hamiltonian

variable {σ : Type} {G : σ → ComplexAlgebraicGroup} {W W' Z Z' : HamiltonianAlgebra G}

/-- The map `π` makes `Z` a quotient of the subalgebra `M` of `W`: its kernel is the trace of `I`,
every element of `Z` comes from `S`, brackets of elements of `S` go to brackets, and the actions and
the comoment maps of `Z` come from those of `W`. -/
structure IsSubquotient (W Z : HamiltonianAlgebra G) (I : Ideal W.carrier)
    (S : Subalgebra ℂ W.carrier) {M : Subalgebra ℂ W.carrier} (π : M →ₐ[ℂ] Z.carrier) : Prop where
  /-- Every element comes from `S`. -/
  exists_mem : ∀ x, ∃ z, z.1 ∈ S ∧ π z = x
  /-- The kernel is the trace of `I`. -/
  eq_zero_iff : ∀ z, π z = 0 ↔ z.1 ∈ I
  /-- Brackets of elements of `S` go to brackets. -/
  bracket : ∀ z w, z.1 ∈ S → w.1 ∈ S →
    ∃ r : M, r.1 = W.poisson.bracket z.1 w.1 ∧ π r = Z.poisson.bracket (π z) (π w)
  /-- The actions come from those of `W`. -/
  act : ∀ s g z, ∃ r : M, r.1 = (W.action s).act g z.1 ∧ π r = (Z.action s).act g (π z)
  /-- The comoment maps come from those of `W`. -/
  comoment : ∀ s ξ, ∃ r : M, r.1 = (W.action s).comoment ξ ∧ π r = (Z.action s).comoment ξ

namespace IsSubquotient

variable {I : Ideal W.carrier} {S M : Subalgebra ℂ W.carrier} {π : M →ₐ[ℂ] Z.carrier}
  {I' : Ideal W'.carrier} {S' M' : Subalgebra ℂ W'.carrier} {π' : M' →ₐ[ℂ] Z'.carrier}

/-- The quotient map is onto. -/
theorem surjective (h : IsSubquotient W Z I S π) : Function.Surjective π :=
  fun x ↦ (h.exists_mem x).imp fun _ ↦ And.right

/-- An isomorphism that matches the subalgebras and the ideals induces one of the subquotients that
goes with the quotient maps. -/
theorem exists_algEquiv (h : IsSubquotient W Z I S π) (h' : IsSubquotient W' Z' I' S' π')
    (e : W.carrier ≃ₐ[ℂ] W'.carrier)
    (he : ∀ u v, e (W.poisson.bracket u v) = W'.poisson.bracket (e u) (e v))
    (hact : ∀ s g u, e ((W.action s).act g u) = (W'.action s).act g (e u))
    (hmom : ∀ s ξ, e ((W.action s).comoment ξ) = (W'.action s).comoment ξ)
    (hI : ∀ z, e z ∈ I' ↔ z ∈ I) (hS : ∀ z, e z ∈ S' ↔ z ∈ S) (hM : ∀ z, e z ∈ M' ↔ z ∈ M) :
    ∃ f : Z.carrier ≃ₐ[ℂ] Z'.carrier, (∀ r r', e r.1 = r'.1 → f (π r) = π' r') ∧
      (∀ x y, f (Z.poisson.bracket x y) = Z'.poisson.bracket (f x) (f y)) ∧
      (∀ s g x, f ((Z.action s).act g x) = (Z'.action s).act g (f x)) ∧
      ∀ s ξ, f ((Z.action s).comoment ξ) = (Z'.action s).comoment ξ := by
  let φ : M →ₐ[ℂ] M' := (e.toAlgHom.comp M.val).codRestrict _ fun z ↦ (hM _).2 z.2
  have hφ : Function.Surjective φ := fun z ↦
    ⟨⟨e.symm z.1, (hM _).1 (by rw [e.apply_symm_apply]; exact z.2)⟩,
      Subtype.ext (e.apply_symm_apply _)⟩
  obtain ⟨f, hf⟩ := IsInvariantQuotient.exists_algEquiv (π := π) (π' := π'.comp φ) (I := I)
    ⟨h.surjective, h.eq_zero_iff⟩
    ⟨h'.surjective.comp hφ, fun z ↦ (h'.eq_zero_iff (φ z)).trans (hI z.1)⟩
  have hr : ∀ (r : M) (r' : M'), e r.1 = r'.1 → f (π r) = π' r' :=
    fun r r' h ↦ (hf r).trans (congrArg π' (Subtype.ext h))
  refine ⟨f, hr, fun x y ↦ ?_, fun s g x ↦ ?_, fun s ξ ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := h.exists_mem x
    obtain ⟨w, hw, rfl⟩ := h.exists_mem y
    obtain ⟨r, h₁, h₂⟩ := h.bracket z w hz hw
    obtain ⟨r', h₁', h₂'⟩ := h'.bracket (φ z) (φ w) ((hS _).2 hz) ((hS _).2 hw)
    rw [hf, hf, ← h₂]
    exact (hr r r' (by rw [h₁, h₁', he]; rfl)).trans h₂'
  · obtain ⟨z, rfl⟩ := h.surjective x
    obtain ⟨r, h₁, h₂⟩ := h.act s g z
    obtain ⟨r', h₁', h₂'⟩ := h'.act s g (φ z)
    rw [hf, ← h₂]
    exact (hr r r' (by rw [h₁, h₁', hact]; rfl)).trans h₂'
  · obtain ⟨r, h₁, h₂⟩ := h.comoment s ξ
    obtain ⟨r', h₁', h₂'⟩ := h'.comoment s ξ
    rw [← h₂]
    exact (hr r r' (by rw [h₁, h₁', hmom])).trans h₂'

/-- An isomorphism that matches the subalgebras and the ideals makes the subquotients isomorphic. -/
theorem isomorphic (h : IsSubquotient W Z I S π) (h' : IsSubquotient W' Z' I' S' π')
    (e : W.carrier ≃ₐ[ℂ] W'.carrier)
    (he : ∀ u v, e (W.poisson.bracket u v) = W'.poisson.bracket (e u) (e v))
    (hact : ∀ s g u, e ((W.action s).act g u) = (W'.action s).act g (e u))
    (hmom : ∀ s ξ, e ((W.action s).comoment ξ) = (W'.action s).comoment ξ)
    (hI : ∀ z, e z ∈ I' ↔ z ∈ I) (hS : ∀ z, e z ∈ S' ↔ z ∈ S) (hM : ∀ z, e z ∈ M' ↔ z ∈ M) :
    Z.Isomorphic Z' :=
  HamiltonianAlgebra.isomorphic_iff.2
    ((h.exists_algEquiv h' e he hact hmom hI hS hM).imp fun _ ↦ And.right)

/-- A quotient of a smaller subalgebra that contains representatives. -/
theorem restrict (h : IsSubquotient W Z I S π) {T : Subalgebra ℂ W.carrier} (hTM : T ≤ M)
    (hTS : T ≤ S) (hT : ∀ z ∈ M, ∃ t ∈ T, t - z ∈ I)
    (hbr : ∀ x ∈ T, ∀ y ∈ T, W.poisson.bracket x y ∈ T)
    (hact : ∀ s g, ∀ x ∈ T, (W.action s).act g x ∈ T) (hmom : ∀ s ξ, (W.action s).comoment ξ ∈ T) :
    IsSubquotient W Z I T (π.comp (Subalgebra.inclusion hTM)) where
  exists_mem x := by
    obtain ⟨z, rfl⟩ := h.surjective x
    obtain ⟨t, ht, htz⟩ := hT z z.2
    refine ⟨⟨t, ht⟩, ht, ?_⟩
    rw [← sub_eq_zero, AlgHom.comp_apply, ← map_sub]
    exact (h.eq_zero_iff _).2 htz
  eq_zero_iff z := h.eq_zero_iff _
  bracket z w hz hw := by
    obtain ⟨r, h₁, h₂⟩ := h.bracket (Subalgebra.inclusion hTM z) (Subalgebra.inclusion hTM w)
      (hTS hz) (hTS hw)
    exact ⟨⟨r, h₁ ▸ hbr z hz w hw⟩, h₁, h₂⟩
  act s g z := by
    obtain ⟨r, h₁, h₂⟩ := h.act s g (Subalgebra.inclusion hTM z)
    exact ⟨⟨r, h₁ ▸ hact s g z z.2⟩, h₁, h₂⟩
  comoment s ξ := by
    obtain ⟨r, h₁, h₂⟩ := h.comoment s ξ
    exact ⟨⟨r, h₁ ▸ hmom s ξ⟩, h₁, h₂⟩

/-- A quotient of a larger subalgebra whose elements have representatives in the smaller one: an
element goes where its representatives do. -/
theorem exists_extension (h : IsSubquotient W Z I M π) {N T : Subalgebra ℂ W.carrier} (hMT : M ≤ T)
    (hN : ∀ z, z ∈ N ↔ ∃ m ∈ M, m - z ∈ I) (hact : ∀ s g, ∀ x ∈ I, (W.action s).act g x ∈ I)
    (hbr : ∀ z ∈ T, ∀ w ∈ T, ∃ x ∈ M, ∃ y ∈ M, x - z ∈ I ∧ y - w ∈ I ∧
      W.poisson.bracket x y - W.poisson.bracket z w ∈ I) :
    ∃ σ : N →ₐ[ℂ] Z.carrier, IsSubquotient W Z I T σ ∧ ∀ z m, m.1 - z.1 ∈ I → σ z = π m := by
  obtain ⟨j, hj, hjπ⟩ := IsInvariantQuotient.exists_lift ⟨h.surjective, h.eq_zero_iff⟩
  let q : N →ₐ[ℂ] j.range := ((Ideal.Quotient.mkₐ ℂ I).comp N.val).codRestrict _ fun z ↦ by
    obtain ⟨m, hm, hmz⟩ := (hN z).1 z.2
    exact ⟨π ⟨m, hm⟩, (hjπ _).trans (Ideal.Quotient.eq.2 hmz)⟩
  let σ := (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp q
  have hσ : ∀ z, j (σ z) = Ideal.Quotient.mk I z.1 := fun z ↦
    congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply (q z))
  have hσπ : ∀ z m, m.1 - z.1 ∈ I → σ z = π m := fun z m hm ↦
    hj ((hσ z).trans ((Ideal.Quotient.eq.2 hm).symm.trans (hjπ m).symm))
  have key : ∀ (w : W.carrier) (m : M), m.1 - w ∈ I → ∃ z : N, z.1 = w ∧ σ z = π m :=
    fun w m hm ↦ ⟨⟨w, (hN w).2 ⟨m, m.2, hm⟩⟩, rfl, hσπ _ m hm⟩
  refine ⟨σ, ⟨fun x ↦ ?_, fun z ↦ ?_, fun z w hz hw ↦ ?_, fun s g z ↦ ?_, fun s ξ ↦ ?_⟩, hσπ⟩
  · obtain ⟨m, rfl⟩ := h.surjective x
    obtain ⟨z, hz, hz'⟩ := key m m (by simp)
    exact ⟨z, hz ▸ hMT m.2, hz'⟩
  · rw [← hj.eq_iff, map_zero, hσ, Ideal.Quotient.eq_zero_iff_mem]
  · obtain ⟨x, hx, y, hy, hxz, hyw, hb⟩ := hbr z hz w hw
    obtain ⟨r, h₁, h₂⟩ := h.bracket ⟨x, hx⟩ ⟨y, hy⟩ hx hy
    rw [hσπ z ⟨x, hx⟩ hxz, hσπ w ⟨y, hy⟩ hyw, ← h₂]
    exact key _ r (h₁ ▸ hb)
  · obtain ⟨m, hm, hmz⟩ := (hN z).1 z.2
    obtain ⟨r, h₁, h₂⟩ := h.act s g ⟨m, hm⟩
    rw [hσπ z ⟨m, hm⟩ hmz, ← h₂]
    exact key _ r (by rw [h₁, ← map_sub]; exact hact s g _ hmz)
  · obtain ⟨r, h₁, h₂⟩ := h.comoment s ξ
    exact h₂ ▸ key _ r (by rw [h₁, sub_self]; exact I.zero_mem)

end IsSubquotient

/-- A stable subalgebra closed under the bracket has a quotient by the trace of an ideal that it
brackets into itself. -/
theorem exists_isSubquotient [∀ s, Algebra.Smooth ℂ (G s).functions] (W : HamiltonianAlgebra G)
    {S : Subalgebra ℂ W.carrier} {I : Ideal W.carrier}
    (hbr : ∀ x ∈ S, ∀ y ∈ S, W.poisson.bracket x y ∈ S)
    (hact : ∀ s g, ∀ x ∈ S, (W.action s).act g x ∈ S)
    (hmom : ∀ s ξ, (W.action s).comoment ξ ∈ S)
    (hbrI : ∀ x ∈ S, ∀ y ∈ I, W.poisson.bracket x y ∈ I)
    (hactI : ∀ s g, ∀ x ∈ I, (W.action s).act g x ∈ I) :
    ∃ (Z : HamiltonianAlgebra G) (π : S →ₐ[ℂ] Z.carrier), IsSubquotient W Z I S π := by
  let K : Ideal S := I.comap S.val
  let π : S →ₐ[ℂ] S ⧸ K := Ideal.Quotient.mkₐ ℂ K
  have hπ : ∀ x : S, π x = 0 ↔ x.1 ∈ I := fun x ↦ Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨Q, hQ⟩ := W.poisson.exists_mapOfSurjective S hbr π Ideal.Quotient.mk_surjective
    fun a b hb ↦ (hπ _).2 (hbrI a a.2 b ((hπ b).1 hb))
  have hc := fun s ↦ GarsideBaxter.MooreTachikawa.exists_subquotientAction (W.action s) S (hact s)
    (fun x y ↦ hbr x x.2 y y.2) (hmom s) K (fun g x hx ↦ hactI s g x hx) Q
      fun x y r hr ↦ (hQ x y).trans (congrArg π (Subtype.ext hr.symm))
  choose c hc hn using hc
  refine ⟨{
    carrier := S ⧸ K
    poisson := Q
    action := c
    act_comm := fun s t h g g' u ↦ ?_
    act_comoment := fun s t h g ξ ↦ ?_ }, π, fun u ↦ ?_, hπ,
      fun x y _ _ ↦ ⟨⟨_, hbr x x.2 y y.2⟩, rfl, (hQ x y).symm⟩,
      fun s g x ↦ ⟨_, rfl, (hc s g x).symm⟩, fun s ξ ↦ ⟨_, rfl, (hn s ξ).symm⟩⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [hc, hc, hc, hc]
    exact congrArg _ (Subtype.ext (W.act_comm _ _ h g g' x))
  · rw [hn, hc]
    exact congrArg _ (Subtype.ext (W.act_comoment _ _ h g ξ))
  · exact (Ideal.Quotient.mk_surjective u).imp fun x hx ↦ ⟨x.2, hx⟩

end FurtherNotions.Hamiltonian
