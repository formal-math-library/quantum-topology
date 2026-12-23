/-
Chains on moduli spaces of surfaces with open and closed boundaries as chains on classes.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Sections
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Classes

/-!
# Chains on moduli spaces and classes of families

The chains on the moduli spaces of surfaces with open and closed boundaries are the chains on the
oriented simplicial sets of the classes of families.

## Main definitions

* `FurtherNotions.OpenClosedModuli.classEquiv`: the comparison of chains.
-/

open CategoryTheory Simplicial ChainFactorization Finsupp Function StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open OrientedSimplicialSet SurfaceChains

variable {L K : Type u} [CommRing K] {d e e' : ℤ} {α β : OpenClosedBoundary L} {m n : ℕ}

theorem surfaceChain_eq_smul (x : TwistedSimplex (det K d α β) n e)
    {o : PairOrientation (outgoingEnds x.1)} {r : K} (h : line x = r • o.power K d) :
    surfaceChain x = r • surfaceChain (ofOriented (K := K) (d := d) ⟨x.1, o⟩) := by
  obtain ⟨X, s⟩ := x
  by_cases he : e = d * X.degree
  · subst he
    refine (congrArg (fun s => surfaceChain (⟨X, s⟩ : TwistedSimplex (det K d α β) n _))
      (Subtype.ext (((endEquiv X).eq_symm_apply.2 h).trans
        ((endEquiv X).symm.map_smul r _)))).trans
          (TwistedSimplex.surfaceChain_smul X r (ofOriented ⟨X, o⟩).2)
  · have hs : s = 0 := Subtype.ext ((s : X.detSections K d e).2 he)
    rw [eq_zero_of_ne h he, hs, TwistedSimplex.surfaceChain_zero, zero_smul]

theorem smul_chain_eq {X : OpenClosedFamily α β n} {o o' : PairOrientation (outgoingEnds X)}
    {r r' : K} (h : r • o.power K d = r' • o'.power K d) :
    r • chain K d (OrientedFamily.cls ⟨X, o⟩) = r' • chain K d (OrientedFamily.cls ⟨X, o'⟩) := by
  rcases eq_or_eq_neg o o' with rfl | rfl
  · rw [eq_of_smul_power_eq h]
  · have h' : r * ((d.negOnePow : ℤ) : K) = r' := eq_of_smul_power_eq
      ((mul_smul _ _ _).trans ((congrArg (r • ·) o'.power_neg.symm).trans h))
    rw [← OrientedFamily.reverse_cls ⟨X, o'⟩, chain_reverse, smul_smul, h']

/-- The chain of classes of a simplex with a section. -/
def toChain (x : TwistedSimplex (det K d α β) n e) : ((surfaceCategory L).hom α β).Chains K d :=
  (exists_line_eq x).choose_spec.choose •
    chain K d (OrientedFamily.cls ⟨x.1, (exists_line_eq x).choose⟩)

theorem toChain_eq {x : TwistedSimplex (det K d α β) n e} {o : PairOrientation (outgoingEnds x.1)}
    {r : K} (h : line x = r • o.power K d) :
    toChain x = r • chain K d (OrientedFamily.cls ⟨x.1, o⟩) :=
  smul_chain_eq ((exists_line_eq x).choose_spec.choose_spec.symm.trans h)

theorem toChain_eq_of_isIso {x y : TwistedSimplex (det K d α β) n e} (h : x.IsIso y) :
    toChain x = toChain y := by
  obtain ⟨X, s⟩ := x
  obtain ⟨f, hf, rfl⟩ : ∃ f : X.simplex ⟶ y.1.simplex, f.1.1 = id ∧
    (detSystem K d α β).map f.op e y.2 = s := h
  obtain ⟨o, r, hr⟩ := exists_line_eq y
  have hc : (OrientedFamily.pull ⟨y.1, o⟩ f).cls = OrientedFamily.cls ⟨y.1, o⟩ :=
    OrientedFamily.cls_eq_cls.2 ⟨f, hf, rfl⟩
  rw [toChain_eq hr, ← hc]
  exact toChain_eq (line_map f hr)

theorem toChain_comap (θ : Fin (m + 1) → Fin (n + 1)) {x : TwistedSimplex (det K d α β) n e}
    {o : PairOrientation (outgoingEnds x.1)} {r : K} (h : line x = r • o.power K d) :
    toChain (x.comap θ) = r • chain K d (OrientedFamily.cls ⟨x.1.comap θ, comapOrientation θ o⟩) :=
  toChain_eq (x := x.comap θ) (line_comap θ h)

theorem toChain_degenerate (i : Fin (n + 1)) (x : TwistedSimplex (det K d α β) n e) :
    toChain (x.comap i.predAbove) = 0 := by
  obtain ⟨o, r, h⟩ := exists_line_eq x
  have := ((surfaceCategory L).hom α β).simplices.σ_mem_degenerate i (OrientedFamily.cls ⟨x.1, o⟩)
  rw [toChain_comap i.predAbove h]
  exact (congrArg (r • ·) (chain_degenerate (((OrientedFamily.map_cls (SimplexCategory.σ i)
    ⟨x.1, o⟩) ▸ this : _)))).trans (smul_zero r)

theorem toChain_smul_add (X : OpenClosedFamily α β n) (r : K)
    (s t : (detSystem K d α β).obj (.op X.simplex) e) :
    toChain (⟨X, r • s + t⟩ : TwistedSimplex (det K d α β) n e) =
      r • toChain ⟨X, s⟩ + toChain ⟨X, t⟩ := by
  obtain ⟨o⟩ := nonempty_orientation X
  obtain ⟨a, ha⟩ := exists_eq_smul_power (line ⟨X, s⟩) o
  obtain ⟨b, hb⟩ := exists_eq_smul_power (line ⟨X, t⟩) o
  have h : line ⟨X, r • s + t⟩ = (r * a + b) • o.power K d :=
    TwistedSimplex.eq_add_smul (line_smul_add X r s t) ha hb
  rw [toChain_eq ha, toChain_eq hb, toChain_eq h, smul_smul, ← add_smul]

theorem chainRelations_le_ker : chainRelations (det K d α β) ≤ LinearMap.ker
    (linearCombination K fun x : Σ n e, TwistedSimplex (det K d α β) n e => toChain x.2.2) := by
  refine Submodule.span_le.2 ?_
  rintro _ ((⟨n, e, x, y, h, rfl⟩ | ⟨n, e, i, x, rfl⟩) | ⟨n, e, X, s, t, r, rfl⟩)
  · simp [toChain_eq_of_isIso h]
  · simp [toChain_degenerate i x]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, map_smul,
      linearCombination_single, one_smul]
    exact sub_eq_zero.2 (toChain_smul_add X r s t)

/-- The chains of classes that chains on the moduli space give. -/
def toClassChains : SurfaceChains (det K d α β) →ₗ[K] ((surfaceCategory L).hom α β).Chains K d :=
  SurfaceChains.lift (fun x => toChain x.2.2) chainRelations_le_ker

theorem toClassChains_surfaceChain (x : TwistedSimplex (det K d α β) n e) :
    toClassChains (surfaceChain x) = toChain x := lift_surfaceChain _ x

/-- The pullback of an oriented family along an isomorphism. -/
abbrev pullOriented (y : OrientedFamily α β n) {X : OpenClosedFamily α β n}
    (f : X.simplex ⟶ y.1.simplex) : TwistedSimplex (det K d α β) n (d * y.1.degree) :=
  ⟨X, (detSystem K d α β).map f.op _ (ofOriented y).2⟩

theorem surfaceChain_ofOriented_eq {x y : OrientedFamily α β n} (h : x.cls = y.cls) :
    surfaceChain (ofOriented (K := K) (d := d) x) = surfaceChain (ofOriented y) := by
  obtain ⟨X, o⟩ := x
  obtain ⟨f, hf, e⟩ : ∃ f : X.simplex ⟶ y.1.simplex, f.1.1 = id ∧ y.pull f = ⟨X, o⟩ :=
    OrientedFamily.cls_eq_cls.1 h
  rw [← e]
  have h₁ := surfaceChain_eq_smul (pullOriented (K := K) (d := d) y f)
    (line_map (y := ofOriented y) f (line_ofOriented y))
  rw [one_smul] at h₁
  exact h₁.symm.trans (surfaceChain_eq_of_isIso ⟨f, hf, rfl⟩)

theorem surfaceChain_ofOriented_neg (x : OrientedFamily α β n) :
    surfaceChain (ofOriented (K := K) (d := d) ⟨x.1, -x.2⟩) =
      ((d.negOnePow : ℤ) : K) • surfaceChain (ofOriented (K := K) (d := d) x) :=
  surfaceChain_eq_smul (ofOriented ⟨x.1, -x.2⟩)
    (((endEquiv x.1).apply_symm_apply _).trans x.2.power_neg)

theorem surfaceChain_ofOriented_comap (θ : Fin (m + 1) → Fin (n + 1)) (x : OrientedFamily α β n) :
    surfaceChain ((ofOriented (K := K) (d := d) x).comap θ) =
      surfaceChain (ofOriented (K := K) (d := d) ⟨x.1.comap θ, comapOrientation θ x.2⟩) := by
  have h := surfaceChain_eq_smul ((ofOriented (K := K) (d := d) x).comap θ)
    (line_comap θ (line_ofOriented x))
  rwa [one_smul] at h

theorem surfaceChain_reverse (σ : ((surfaceCategory L).hom α β).simplices _⦋n⦌) :
    surfaceChain (ofOriented (K := K) (d := d) (surjInv OrientedFamily.cls_surjective
      (((surfaceCategory L).hom α β).reverse σ))) = ((d.negOnePow : ℤ) : K) •
        surfaceChain (ofOriented (K := K) (d := d) (surjInv OrientedFamily.cls_surjective σ)) := by
  rw [← surfaceChain_ofOriented_neg]
  refine surfaceChain_ofOriented_eq ?_
  refine (surjInv_eq OrientedFamily.cls_surjective _).trans ?_
  rw [← OrientedFamily.reverse_cls (surjInv OrientedFamily.cls_surjective σ),
    surjInv_eq OrientedFamily.cls_surjective]

theorem surfaceChain_eq_zero {σ : ((surfaceCategory L).hom α β).simplices _⦋n⦌}
    (h : σ ∈ ((surfaceCategory L).hom α β).simplices.degenerate n) :
    surfaceChain (ofOriented (K := K) (d := d) (surjInv OrientedFamily.cls_surjective σ)) = 0 := by
  cases n with
  | zero => simp at h
  | succ n =>
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at h
    obtain ⟨i, σ, rfl⟩ := h
    obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
    refine (surfaceChain_ofOriented_eq ?_).trans
      ((surfaceChain_ofOriented_comap i.predAbove x).symm.trans (surfaceChain_degenerate i _))
    rw [surjInv_eq OrientedFamily.cls_surjective]
    exact OrientedFamily.map_cls (SimplexCategory.σ i) x

/-- The chains on the moduli space that chains of classes give. -/
def ofClassChains : ((surfaceCategory L).hom α β).Chains K d →ₗ[K] SurfaceChains (det K d α β) :=
  OrientedSimplicialSet.lift
    (fun _ σ => surfaceChain (ofOriented (surjInv OrientedFamily.cls_surjective σ)))
    (fun _ => surfaceChain_reverse) fun _ _ => surfaceChain_eq_zero

theorem ofClassChains_chain (x : OrientedFamily α β n) :
    ofClassChains (chain K d x.cls) = surfaceChain (ofOriented x) :=
  (lift_chain _ _ _ _).trans (surfaceChain_ofOriented_eq (surjInv_eq _ _))

theorem toClassChains_ofOriented (x : OrientedFamily α β n) :
    toClassChains (surfaceChain (ofOriented x)) = chain K d x.cls := by
  have h : toChain (ofOriented (K := K) (d := d) x) = (1 : K) • chain K d x.cls :=
    toChain_eq (x := ofOriented x) (line_ofOriented x)
  rw [toClassChains_surfaceChain, h, one_smul]

theorem hom_ext_ofOriented {M : Type*} [AddCommGroup M] [Module K M]
    {f g : SurfaceChains (det K d α β) →ₗ[K] M} (h : ∀ {n : ℕ} (x : OrientedFamily α β n),
      f (surfaceChain (ofOriented x)) = g (surfaceChain (ofOriented x))) : f = g :=
  SurfaceChains.hom_ext fun x => by
    obtain ⟨o, r, hr⟩ := exists_line_eq x
    rw [surfaceChain_eq_smul x hr, map_smul, map_smul, h]

variable (K d α β) in
/-- The chains on the moduli space as chains on the oriented simplicial set of classes. -/
def classEquiv : SurfaceChains (det K d α β) ≃ₗ[K] ((surfaceCategory L).hom α β).Chains K d :=
  .ofLinearMap toClassChains ofClassChains
    (chains_ext fun σ => by
      obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
      exact (congrArg toClassChains (ofClassChains_chain x)).trans (toClassChains_ofOriented x))
    (hom_ext_ofOriented fun x =>
      (congrArg ofClassChains (toClassChains_ofOriented x)).trans (ofClassChains_chain x))

theorem classEquiv_surfaceChain (x : TwistedSimplex (det K d α β) n e) :
    classEquiv K d α β (surfaceChain x) = toChain x := toClassChains_surfaceChain x

end FurtherNotions.OpenClosedModuli
