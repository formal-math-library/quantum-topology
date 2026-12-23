/-
Composition of Hamiltonian algebras in stages.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Stages
import Canon.Lemmas.FurtherNotions.Hamiltonian.MiddleGroups

/-!
# Composition in stages

Composing `X` with `Y` and the result with `W`, through the reduced zero loci, is a quotient of the
functions on the triple product that both families of middle groups fix by those that vanish on the
zero locus of both moment maps.

## Main results

* `FurtherNotions.Hamiltonian.mem_radical_sup_span_iff`: radicals in stages.
* `FurtherNotions.Hamiltonian.exists_isSubquotient_triple`: composition in stages.
-/

noncomputable section

open TensorProduct RightComodule HamiltonianAlgebra GarsideBaxter.MooreTachikawa

namespace FurtherNotions.Hamiltonian

/-- Let `π` be a quotient of a subalgebra `S` by the trace of an ideal between `I` and its radical,
and let `R` be a projection onto `S`, linear over `S`, that preserves `I`.  An element of `S` lies
in the radical of the ideal of `I` and of elements `m i` of `S` exactly when its image lies in the
radical of the ideal of the images of the `m i`. -/
theorem mem_radical_sup_span_iff {A Z α : Type} [CommRing A] [Algebra ℂ A] [CommRing Z]
    [Algebra ℂ Z] {S : Subalgebra ℂ A} {I K : Ideal A} {π : S →ₐ[ℂ] Z}
    (hπ : IsInvariantQuotient S K π) (hIK : I ≤ K) (hKI : K ≤ I.radical) {R : A →ₗ[ℂ] A}
    (hR : ∀ x, R x ∈ S) (hRS : ∀ s ∈ S, ∀ x, R (s * x) = s * R x) (hR₁ : R 1 = 1)
    (hRI : ∀ x ∈ I, R x ∈ I) (m : α → S) (x : S) :
    (x : A) ∈ (I ⊔ Ideal.span (Set.range fun i ↦ (m i : A))).radical ↔
      π x ∈ (Ideal.span (Set.range fun i ↦ π (m i))).radical := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hn
    obtain ⟨c, rfl⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1 hb
    let ρ : A →ₗ[ℂ] Z := π.toLinearMap ∘ₗ R.codRestrict (Subalgebra.toSubmodule S) hR
    have hρ : ∀ (s : S) y, ρ (s * y) = π s * ρ y := fun s y ↦
      (congrArg π (Subtype.ext (hRS s s.2 y))).trans (map_mul π s ⟨R y, hR y⟩)
    have hx : π (x ^ n) = ρ (x.1 ^ n) := by
      have h := hρ (x ^ n) 1
      rwa [mul_one, show ρ 1 = 1 from (congrArg π (Subtype.ext hR₁)).trans (map_one π), mul_one,
        eq_comm] at h
    rw [← map_pow, hx, ← hab, map_add, show ρ a = 0 from (hπ.2 _).2 (hIK (hRI a ha)), zero_add,
      map_finsuppSum]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    show ρ (c i * m i) ∈ _
    rw [mul_comm, hρ]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · have hx : π (x ^ n) ∈ (Ideal.span (Set.range m)).map π := by
      rwa [Ideal.map_span, ← Set.range_comp, map_pow]
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective π hπ.1).1 hx
    refine (Ideal.radical_isRadical _) ⟨n, ?_⟩
    rw [← sub_add_cancel (x.1 ^ n) y.1]
    refine add_mem (Ideal.radical_mono le_sup_left (hKI ((hπ.2 (x ^ n - y)).1 ?_)))
      (Ideal.le_radical (Ideal.mem_sup_right ?_))
    · rw [map_sub, hyx, sub_self]
    · have h := Ideal.mem_map_of_mem S.val hy
      rwa [Ideal.map_span, ← Set.range_comp] at h

/-- The elements of a tensor product that endomorphisms of the first factor fix. -/
theorem mem_range_map_val_iff {A C α : Type} [CommRing A] [Algebra ℂ A] [CommRing C] [Algebra ℂ C]
    {S : Subalgebra ℂ A} {f : α → A →ₐ[ℂ] A} (hS : ∀ x, x ∈ S ↔ ∀ i, f i x = x) (z : A ⊗[ℂ] C) :
    z ∈ (Algebra.TensorProduct.map S.val (AlgHom.id ℂ C)).range ↔
      ∀ i, Algebra.TensorProduct.map (f i) (AlgHom.id ℂ C) z = z := by
  classical
  let v := Module.Basis.ofVectorSpace ℂ C
  let E := TensorProduct.equivFinsuppOfBasisRight (M := A) v
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨y, rfl⟩ i
    exact DFunLike.congr_fun (Algebra.TensorProduct.ext' fun u w ↦
      congrArg (· ⊗ₜ[ℂ] w) ((hS u).1 u.2 i) :
        (Algebra.TensorProduct.map (f i) (AlgHom.id ℂ C)).comp
          (Algebra.TensorProduct.map S.val (AlgHom.id ℂ C)) =
            Algebra.TensorProduct.map S.val (AlgHom.id ℂ C)) y
  · have hE : ∀ (f : A →ₐ[ℂ] A) (z : A ⊗[ℂ] C) m,
        E (Algebra.TensorProduct.map f (AlgHom.id ℂ C) z) m = f (E z m) := fun f z m ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
      | tmul u v => simp [E]
    have hmem : ∀ m, E z m ∈ S := fun m ↦ (hS _).2 fun i ↦ by rw [← hE, hz i]
    rw [← E.symm_apply_apply z, TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    exact Subalgebra.sum_mem _ fun m _ ↦ ⟨(⟨E z m, hmem m⟩ : S) ⊗ₜ v m, rfl⟩

variable {ι κ ν τ : Type} {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
  {c : ν → ComplexAlgebraicGroup} {d : τ → ComplexAlgebraicGroup}

/-- A quotient of a subalgebra of `A` gives one of a subalgebra of the product of `A` with `W`, and
the middle groups act alike on both. -/
theorem IsSubquotient.exists_outer {A U : HamiltonianAlgebra (Sum.elim a b)} {I : Ideal A.carrier}
    {S : Subalgebra ℂ A.carrier} {π : S →ₐ[ℂ] U.carrier} (h : IsSubquotient A U I S π)
    (W : HamiltonianAlgebra (Sum.elim b c)) :
    ∃ π' : (Algebra.TensorProduct.map S.val (AlgHom.id ℂ W.carrier)).range →ₐ[ℂ]
        U.carrier ⊗[ℂ] W.carrier,
      IsSubquotient (outer A W) (outer U W)
        (I.map (Algebra.TensorProduct.includeLeft : A.carrier →ₐ[ℂ] A.carrier ⊗[ℂ] W.carrier))
        (Algebra.TensorProduct.map S.val (AlgHom.id ℂ W.carrier)).range π' ∧
      (∀ k g z, ∃ r, r.1 = diagonalAct A W k g z.1 ∧ π' r = diagonalAct U W k g (π' z)) ∧
      ∀ k ξ, ∃ r, r.1 = (middleAction A W k).comoment ξ ∧
        π' r = (middleAction U W k).comoment ξ := by
  obtain ⟨π', hπ', hΦ⟩ :=
    IsInvariantQuotient.exists_tensor ⟨h.surjective, h.eq_zero_iff⟩ W.carrier
  let Φ := Algebra.TensorProduct.map S.val (AlgHom.id ℂ W.carrier)
  have hmap : ∀ {f : A.carrier →ₐ[ℂ] A.carrier} {f' : U.carrier →ₐ[ℂ] U.carrier}
      (_ : ∀ s : S, ∃ r : S, r.1 = f s ∧ π r = f' (π s)) (g : W.carrier →ₐ[ℂ] W.carrier)
      (z : Φ.range), ∃ r : Φ.range, r.1 = Algebra.TensorProduct.map f g z.1 ∧
        π' r = Algebra.TensorProduct.map f' g (π' z) := fun hf g z ↦ by
    obtain ⟨y, rfl⟩ := Φ.rangeRestrict_surjective z
    obtain ⟨w, hw, hw'⟩ := TensorProduct.exists_lift_map (φ := S.val) (π := π) hf g y
    exact ⟨Φ.rangeRestrict w, hw, (hΦ w).trans (hw'.trans (congrArg _ (hΦ y).symm))⟩
  refine ⟨π', isSubquotient_outer_iff.2 ⟨fun x ↦ (hπ'.1 x).imp fun z hz ↦ ⟨z.2, hz⟩, hπ'.2,
    fun z w _ _ ↦ ?_, fun i g z ↦ ?_, fun m g z ↦ ?_, fun i ξ ↦ ?_, fun m ξ ↦ ?_⟩,
    fun k g ↦ hmap (h.act (.inr k) g) _, fun k ξ ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := Φ.rangeRestrict_surjective z
    obtain ⟨y', rfl⟩ := Φ.rangeRestrict_surjective w
    obtain ⟨r, hr, hr'⟩ := TensorProduct.exists_lift_bracket (φ := S.val) (π := π) W.poisson
      (P := A.poisson) (Q := U.poisson) (fun s s' ↦ h.bracket s s' s.2 s'.2) y y'
    exact ⟨Φ.rangeRestrict r, hr, (hΦ r).trans (hr'.trans (congrArg₂
      (fun u v ↦ (outer U W).poisson.bracket u v) (hΦ y).symm (hΦ y').symm))⟩
  · obtain ⟨r, hr, hr'⟩ := hmap (h.act (.inl i) g) (AlgHom.id ℂ _) z
    exact ⟨r, hr, hr'.trans (DFunLike.congr_fun (outer_act_inl i g) _).symm⟩
  · obtain ⟨r, hr, hr'⟩ := hmap (f := AlgHom.id ℂ _) (f' := AlgHom.id ℂ _)
      (fun s ↦ ⟨s, rfl, rfl⟩) ((W.action (.inr m)).act g) z
    exact ⟨r, hr, hr'.trans (DFunLike.congr_fun (outer_act_inr m g) _).symm⟩
  · obtain ⟨r, hr, hr'⟩ := h.comoment (.inl i) ξ
    exact ⟨Φ.rangeRestrict (r ⊗ₜ 1), congrArg (· ⊗ₜ[ℂ] _) hr,
      (hΦ _).trans (congrArg (· ⊗ₜ[ℂ] _) hr')⟩
  · exact ⟨Φ.rangeRestrict (1 ⊗ₜ (W.action (.inr m)).comoment ξ), rfl,
      (hΦ _).trans (congrArg (· ⊗ₜ[ℂ] _) (map_one π))⟩
  · obtain ⟨r, hr, hr'⟩ := h.comoment (.inr k) ξ
    exact ⟨Φ.rangeRestrict (r ⊗ₜ 1 + 1 ⊗ₜ (W.action (.inl k)).comoment ξ),
      (map_add Φ _ _).trans (congrArg (· ⊗ₜ[ℂ] (1 : W.carrier) + _) hr),
      (hΦ _).trans ((map_add _ _ _).trans (congrArg₂ (fun u v ↦ u ⊗ₜ[ℂ] (1 : W.carrier) +
        v ⊗ₜ[ℂ] (W.action (.inl k)).comoment ξ) hr' (map_one π)))⟩

/-- A quotient of a subalgebra of a quotient is a quotient of a subalgebra. -/
theorem IsSubquotient.exists_trans {σ : Type} {G : σ → ComplexAlgebraicGroup}
    {W Z P : HamiltonianAlgebra G} {I K : Ideal W.carrier} {S F : Subalgebra ℂ W.carrier}
    {π : S →ₐ[ℂ] Z.carrier} (h : IsSubquotient W Z I S π) {I' : Ideal Z.carrier}
    {S' : Subalgebra ℂ Z.carrier} {ρ : S' →ₐ[ℂ] P.carrier} (h' : IsSubquotient Z P I' S' ρ)
    (hbr : ∀ x ∈ F, ∀ y ∈ F, W.poisson.bracket x y ∈ F)
    (hact : ∀ s g, ∀ x ∈ F, (W.action s).act g x ∈ F) (hmom : ∀ s ξ, (W.action s).comoment ξ ∈ F)
    (hF : ∀ z : S, z.1 ∈ F → π z ∈ S') (hS : ∀ y ∈ S', ∃ z : S, z.1 ∈ F ∧ π z = y)
    (hK : ∀ z : S, z.1 ∈ K ↔ π z ∈ I') :
    ∃ τ : (S ⊓ F : Subalgebra ℂ W.carrier) →ₐ[ℂ] P.carrier, IsSubquotient W P K (S ⊓ F) τ := by
  let j := Subalgebra.inclusion (inf_le_left : S ⊓ F ≤ S)
  refine ⟨ρ.comp ((π.comp j).codRestrict S' fun z ↦ hF (j z) z.2.2), fun x ↦ ?_,
    fun z ↦ (h'.eq_zero_iff _).trans (hK (j z)).symm, fun z w _ _ ↦ ?_, fun s g z ↦ ?_,
    fun s ξ ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := h'.surjective x
    obtain ⟨z, hz, hzy⟩ := hS y y.2
    exact ⟨⟨z, z.2, hz⟩, ⟨z.2, hz⟩, congrArg ρ (Subtype.ext hzy)⟩
  · obtain ⟨r, hr, hr'⟩ := h.bracket (j z) (j w) z.2.1 w.2.1
    obtain ⟨q, hq, hq'⟩ := h'.bracket ⟨_, hF (j z) z.2.2⟩ ⟨_, hF (j w) w.2.2⟩ (hF _ z.2.2)
      (hF _ w.2.2)
    exact ⟨⟨r, r.2, hr ▸ hbr z z.2.2 w w.2.2⟩, hr,
      (congrArg ρ (Subtype.ext (hr'.trans hq.symm))).trans hq'⟩
  · obtain ⟨r, hr, hr'⟩ := h.act s g (j z)
    obtain ⟨q, hq, hq'⟩ := h'.act s g ⟨_, hF (j z) z.2.2⟩
    exact ⟨⟨r, r.2, hr ▸ hact s g z z.2.2⟩, hr,
      (congrArg ρ (Subtype.ext (hr'.trans hq.symm))).trans hq'⟩
  · obtain ⟨r, hr, hr'⟩ := h.comoment s ξ
    obtain ⟨q, hq, hq'⟩ := h'.comoment s ξ
    exact ⟨⟨r, r.2, hr ▸ hmom s ξ⟩, hr, (congrArg ρ (Subtype.ext (hr'.trans hq.symm))).trans hq'⟩

variable (X : HamiltonianAlgebra (Sum.elim a b)) (Y : HamiltonianAlgebra (Sum.elim b c))
  (W : HamiltonianAlgebra (Sum.elim c d))

/-- The functions on a triple product that both families of middle groups fix. -/
def tripleFixed : Subalgebra ℂ ((X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] W.carrier) :=
  (Algebra.TensorProduct.map (invariantsModulo X Y ⊥).val (AlgHom.id ℂ W.carrier)).range ⊓
    invariantsModulo (outer X Y) W ⊥

variable {X Y} in
/-- The functions on a triple product fixed by the first family of middle groups. -/
theorem mem_range_map_invariants_iff {C : Type} [CommRing C] [Algebra ℂ C]
    (z : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] C) :
    z ∈ (Algebra.TensorProduct.map (invariantsModulo X Y ⊥).val (AlgHom.id ℂ C)).range ↔
      ∀ k g, Algebra.TensorProduct.map (diagonalAct X Y k g) (AlgHom.id ℂ C) z = z :=
  (mem_range_map_val_iff (f := fun p : Σ k, (b k).Point ↦ diagonalAct X Y p.1 p.2) (fun _ ↦
    mem_invariantsModulo_bot.trans ⟨fun h p ↦ h p.1 p.2, fun h k g ↦ h ⟨k, g⟩⟩) z).trans
      ⟨fun h k g ↦ h ⟨k, g⟩, fun h p ↦ h p.1 p.2⟩

variable {X Y W} in
/-- The functions on a triple product fixed by both families of middle groups. -/
theorem mem_tripleFixed {z : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] W.carrier} :
    z ∈ tripleFixed X Y W ↔
      (∀ k g, Algebra.TensorProduct.map (diagonalAct X Y k g) (AlgHom.id ℂ W.carrier) z = z) ∧
        ∀ l g, diagonalAct (outer X Y) W l g z = z :=
  and_congr (mem_range_map_invariants_iff z) mem_invariantsModulo_bot

/-- The functions on a triple product that vanish on the zero locus of both moment maps. -/
def tripleIdeal : Ideal ((X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] W.carrier) :=
  ((momentIdeal X Y).map (Algebra.TensorProduct.includeLeft :
    X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] W.carrier) ⊔
      momentIdeal (outer X Y) W).radical

variable {X Y W} [∀ k, Algebra.Smooth ℂ (b k).functions] [∀ l, Algebra.Smooth ℂ (c l).functions]
  [Finite κ] [Finite ν] {μ : ∀ k, (b k).functions →ₗ[ℂ] ℂ} {η : ∀ l, (c l).functions →ₗ[ℂ] ℂ}

/-- Composition in stages. -/
theorem exists_isSubquotient_triple (hμ : ∀ k, IsNormalizedIntegral (μ k))
    (hη : ∀ l, IsNormalizedIntegral (η l)) {U : HamiltonianAlgebra (Sum.elim a c)}
    {P : HamiltonianAlgebra (Sum.elim a d)} (hU : IsReducedComposite X Y U)
    (hP : IsReducedComposite U W P) : ∃ τ : tripleFixed X Y W →ₐ[ℂ] P.carrier,
      IsSubquotient (outer (outer X Y) W) P (tripleIdeal X Y W) (tripleFixed X Y W) τ := by
  obtain ⟨π, hπ⟩ := (isReducedComposite_iff_fixed hμ fun z ↦ mem_invariantsModulo_bot).1 hU
  obtain ⟨ρ, hρ⟩ := (isReducedComposite_iff_fixed hη fun z ↦ mem_invariantsModulo_bot).1 hP
  obtain ⟨π', hπ', hact, hmom⟩ := hπ.exists_outer W
  have hF := fun z ↦ mem_invariantsModulo_bot (X := outer X Y) (Y := W) (z := z)
  refine hπ'.exists_trans hρ
    (fun x hx y hy ↦ (hF _).2 fun k g ↦ diagonalAct_bracket ((hF x).1 hx k g) ((hF y).1 hy k g))
    (fun s g x hx ↦ (hF _).2 fun k h ↦
      (diagonalAct_outer_act s g k h x).trans (congrArg _ ((hF x).1 hx k h)))
    (fun s ξ ↦ (hF _).2 (diagonalAct_outer_comoment s ξ)) (fun z hz ↦ ?_) (fun y hy ↦ ?_)
    fun z ↦ ?_
  · refine mem_invariantsModulo_bot.2 fun k g ↦ ?_
    obtain ⟨r, hr, hr'⟩ := hact k g z
    rw [← hr', show r = z from Subtype.ext (hr.trans ((hF _).1 hz k g))]
  · obtain ⟨z, rfl⟩ := hπ'.surjective y
    obtain ⟨R, hR, -, -, hR'⟩ := exists_averaging (d := middleAction (outer X Y) W) hη
      middleAction_comm (S := invariantsModulo (outer X Y) W ⊥) fun z ↦
        (hF z).trans (forall₂_congr fun k g ↦ by rw [middleAction_act])
    have hd := fun k g x ↦ DFunLike.congr_fun (middleAction_act (X := outer X Y) (Y := W) k g) x
    obtain ⟨r, hr, hrz⟩ := hR' ((LinearMap.ker π'.toLinearMap).map (Subalgebra.val _).toLinearMap)
      (fun k g x hx ↦ by
        obtain ⟨r, hr, rfl⟩ := hx
        obtain ⟨s, hs, hs'⟩ := hact k g r
        exact ⟨s, hs'.trans ((congrArg _ hr).trans (map_zero _)), hs.trans (hd k g _).symm⟩)
      z.1 fun k g ↦ by
        obtain ⟨s, hs, hs'⟩ := hact k g z
        refine ⟨s - z, (map_sub π' s z).trans ?_, congrArg (· - z.1) (hs.trans (hd k g _).symm)⟩
        rw [hs', mem_invariantsModulo_bot.1 hy k g, sub_self]
    refine ⟨z + r, ?_, (map_add π' z r).trans ((congrArg _ hr).trans (add_zero _))⟩
    rw [show (z + r).1 = R z.1 from (congrArg (z.1 + ·) hrz).trans (add_sub_cancel _ _)]
    exact hR z.1
  · choose m hm hm' using fun p : Σ l, (c l).LieAlg ↦ hmom p.1 p.2
    have hf : ∀ k g, ((middleAction X Y k).extendLeft W.poisson).act g =
        Algebra.TensorProduct.map (diagonalAct X Y k g) (AlgHom.id ℂ W.carrier) := fun k g ↦
      Algebra.TensorProduct.ext' fun u w ↦ (HamiltonianAction.act_extendLeft _ g u w).trans
        (by rw [middleAction_act]; rfl)
    obtain ⟨R, hR, hRS, hRI, hR'⟩ := exists_averaging
      (d := fun k ↦ (middleAction X Y k).extendLeft W.poisson) hμ (fun k l h g g' x ↦ by
        rw [hf, hf]
        refine map_map_comm (fun u ↦ ?_) (fun _ ↦ rfl) x
        rw [← middleAction_act, ← middleAction_act, middleAction_comm k l h])
      fun x ↦ (mem_range_map_invariants_iff x).trans (forall₂_congr fun k g ↦ by rw [hf])
    have key := mem_radical_sup_span_iff ⟨hπ'.surjective, hπ'.eq_zero_iff⟩
      (Ideal.map_mono Ideal.le_radical) (Ideal.map_radical_le _) hR hRS
      (sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 (hR' ⊥ (fun k g x hx ↦ by
        rw [(Submodule.mem_bot ℂ).1 hx, map_zero]; exact zero_mem _) 1 fun k g ↦ by
          rw [map_one, sub_self]; exact zero_mem _)))
      (hRI (((momentIdeal X Y).map _).restrictScalars ℂ) fun k g x hx ↦ ?_) m z
    · rwa [show Ideal.span (Set.range fun p ↦ (m p).1) = momentIdeal (outer X Y) W from
        congrArg (Ideal.span ∘ Set.range) (funext hm),
        show Ideal.span (Set.range fun p ↦ π' (m p)) = momentIdeal U W from
          congrArg (Ideal.span ∘ Set.range) (funext hm')] at key
    · refine (Ideal.map_le_iff_le_comap.2 fun u hu ↦ ?_ : (momentIdeal X Y).map _ ≤
        ((momentIdeal X Y).map _).comap (((middleAction X Y k).extendLeft W.poisson).act g)) hx
      rw [hf]
      exact Ideal.mem_map_of_mem Algebra.TensorProduct.includeLeft
        (diagonalAct_mem_momentIdeal k g hu)

end FurtherNotions.Hamiltonian
