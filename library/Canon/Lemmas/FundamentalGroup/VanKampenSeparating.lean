import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.Group.End

/-!
# A two-sided collar in a simply connected space

Let `Φ` be an open embedding of `B × ℝ` into a simply connected space `X` and `U` an open subset
of `X` whose complement is the image of the height `0`, as in
`Canon/Lemmas/FundamentalGroup/VanKampenCollar.lean`.  Since `X` has no loop that crosses the
collar once, `U` falls into two sides, and every loop of `U` is, up to the loops of the collar
pushed to the heights `1` and `-1`, homologically trivial.  This file proves the part of this
statement that the computation of linking numbers with a closed surface needs: a family of
homomorphisms from the fundamental groups of `U` to a commutative group that kills, for every loop
of `B`, the product of its two push-offs, is trivial.

The proof applies the cocycle form of the theorem of Seifert and van Kampen for a collar
(`VanKampen.exists_extension_of_collar`) with values in the group of permutations of the
commutative group `H`: a path inside `U` acts by the translation by its value, and the vertical
paths of the collar act by the reflections `x ↦ q b / x`.  No connectedness of `U` is used.

## Main results

* `VanKampen.exists_pathFunction_of_family`: a family of homomorphisms from the fundamental groups
  at all base points to a commutative group, compatible with the changes of base point, comes from
  a multiplicative, homotopy invariant function on paths.
* `VanKampen.eq_one_of_collar_of_simplyConnected`: a cocycle on the paths inside `U` whose values
  on the two push-offs of every path of `B` multiply to a coboundary is trivial on the loops
  inside `U`.
* `VanKampen.family_eq_one_of_collar`: the statement for families of homomorphisms.
-/

open Set unitInterval Topology

namespace VanKampen

section Family

variable {Y : Type*} [TopologicalSpace Y] {H : Type*} [CommGroup H]

/-- Every space has a choice of one point in each path component, with a path from the chosen
point of its component to every point. -/
theorem exists_pathComponent_representatives (Y : Type*) [TopologicalSpace Y] :
    ∃ (u : Y → Y) (_ : ∀ y, Path (u y) y), ∀ y y', Joined y y' → u y = u y' := by
  classical
  refine ⟨fun y => Quotient.out (Quotient.mk (pathSetoid Y) y), fun y => ?_, fun y y' h => ?_⟩
  · have h : (pathSetoid Y).r (Quotient.out (Quotient.mk (pathSetoid Y) y)) y :=
      Quotient.exact (Quotient.out_eq _)
    exact Joined.somePath h
  · exact congrArg Quotient.out (Quotient.sound h)

/-- The value of a family of homomorphisms on the loop that runs from a point `r` along a path
`A`, along two composable paths and back along a path `C` is the product of the values on the two
loops through an intermediate path `B`. -/
private theorem family_mul (f : ∀ y : Y, FundamentalGroup Y y →* H) {r r' r'' a b c : Y}
    (A : Path r a) (B : Path r' b) (C : Path r'' c) (p : Path a b) (q : Path b c)
    (h : r = r') (h' : r' = r'') (h'' : r = r'') :
    f r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((A.trans ((p.trans q).trans C.symm)).cast rfl h''))) =
      f r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((A.trans (p.trans B.symm)).cast rfl h))) *
      f r' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((B.trans (q.trans C.symm)).cast rfl h'))) := by
  subst h h'
  rw [mul_comm, ← map_mul, FundamentalGroup.mul_def]
  exact congrArg (fun c => f r c)
    (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.conj_trans _ _ _ _ _))

/-- The value of a family of homomorphisms on the loop that runs from a point `r` along a path
`A`, along a path `p` and back along a path `B` only depends on the homotopy class of `p`. -/
private theorem family_congr (f : ∀ y : Y, FundamentalGroup Y y →* H) {r r' a b : Y}
    (A : Path r a) (B : Path r' b) {p q : Path a b} (hpq : p.Homotopic q) (h : r = r') :
    f r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((A.trans (p.trans B.symm)).cast rfl h))) =
      f r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((A.trans (q.trans B.symm)).cast rfl h))) := by
  subst h
  exact congrArg (fun c => f r (FundamentalGroup.fromPath c))
    (Path.Homotopic.Quotient.eq.2
      ((Path.Homotopic.refl _).hcomp (hpq.hcomp (Path.Homotopic.refl _))))

/-- **A family of homomorphisms as a function on paths.**  Let `f y`, for every point `y` of a
space, be a homomorphism from the fundamental group at `y` to a commutative group, such that the
change of base point along any path carries `f y` to `f y'`.  Then there is a multiplicative,
homotopy invariant function on the paths of the space whose value on every loop is the value of
the family on the class of the loop. -/
theorem exists_pathFunction_of_family (f : ∀ y : Y, FundamentalGroup Y y →* H)
    (hf : ∀ {y y' : Y} (p : Path y y') (g : FundamentalGroup Y y),
      f y' (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) = f y g) :
    ∃ Λ : ∀ a b : Y, Path a b → H,
      (∀ {a b c : Y} (p : Path a b) (q : Path b c), Λ _ _ (p.trans q) = Λ _ _ p * Λ _ _ q) ∧
      (∀ {a b : Y} (p q : Path a b), p.Homotopic q → Λ _ _ p = Λ _ _ q) ∧
      ∀ {a : Y} (p : Path a a),
        Λ _ _ p = f a (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) := by
  obtain ⟨u, η, hu⟩ := exists_pathComponent_representatives Y
  refine ⟨fun a b p => f (u a) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (((η a).trans (p.trans (η b).symm)).cast rfl (hu a b (⟨p⟩ : Joined a b))))),
    fun p q => ?_, fun p q hpq => ?_, fun {a} p => ?_⟩
  · exact family_mul f (η _) (η _) (η _) p q _ _ _
  · exact family_congr f (η _) (η _) hpq _
  · show f (u a) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((η a).trans (p.trans (η a).symm)).cast rfl rfl))) = _
    rw [Path.cast_rfl_rfl, ← hf (η a)]
    congr 1
    have h := FundamentalGroup.mk_trans_trans_symm (η a) p
    have h2 : Path.Homotopic.Quotient.mk ((η a).trans (p.trans (η a).symm)) =
        Path.Homotopic.Quotient.mk (((η a).trans p).trans (η a).symm) :=
      (Quotient.sound ⟨Path.Homotopy.transAssoc (η a) p (η a).symm⟩ :
        Path.Homotopic.Quotient.mk (((η a).trans p).trans (η a).symm) = _).symm
    rw [h2]
    show FundamentalGroup.fundamentalGroupMulEquivOfPath (η a)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((η a).trans p).trans (η a).symm))) = _
    rw [h]
    have h3 := FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply (η a).symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    rw [Path.symm_symm] at h3
    exact h3

end Family

section Collar

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {H : Type*} [CommGroup H]
  {Φ : B × ℝ → X} {U : Set X}

/-- **A cocycle on the complement of a collar in a simply connected space.**  Let `Φ` be an open
embedding of `B × ℝ` into a simply connected space `X` and `U` an open set whose complement is
the image of the height `0`.  Let `Λ` be a cocycle on the paths inside `U` with values in a
commutative group, and suppose that for every path `β` of `B` the product of the values of `Λ`
on `β` pushed to the heights `-1` and `1` is `q b / q b'`, for a function `q` on `B` and the end
points `b`, `b'` of `β`.  Then `Λ` is trivial on every loop inside `U`. -/
theorem eq_one_of_collar_of_simplyConnected [SimplyConnectedSpace X] (hΦ : IsOpenEmbedding Φ)
    (hU : IsOpen U) (hcut : Uᶜ = Φ '' {z : B × ℝ | z.2 = 0})
    {Λ : ∀ a b : X, Path a b → H} (hΛ : IsCocycleOn U Λ) (q : B → H)
    (hq : ∀ {b b' : B} (β : Path b b'),
      Λ _ _ ((levelPath (-1) β).map hΦ.continuous) * Λ _ _ ((levelPath 1 β).map hΦ.continuous) =
        q b / q b')
    {a : X} (p : Path a a) (hp : ∀ t, p t ∈ U) : Λ _ _ p = 1 := by
  -- a path inside `U` acts on `H` by a translation, a vertical path by a reflection
  have hΘ : IsCocycleOn U fun a b (p : Path a b) => (Equiv.mulLeft (Λ a b p) : Equiv.Perm H) := by
    refine ⟨fun p q hp hq => ?_, fun p q hp hq h => ?_⟩
    · show Equiv.mulLeft _ = Equiv.mulLeft _ * Equiv.mulLeft _
      rw [hΛ.1 p q hp hq]
      ext x
      simp
    · show Equiv.mulLeft _ = Equiv.mulLeft _
      rw [hΛ.2 p q hp hq h]
  have hτ : ∀ {b b' : B} (β : Path b b'),
      (Equiv.mulLeft (Λ _ _ ((levelPath (-1) β).map hΦ.continuous)) : Equiv.Perm H) =
        (Equiv.divLeft (q b) : Equiv.Perm H)⁻¹ *
          Equiv.mulLeft (Λ _ _ ((levelPath 1 β).map hΦ.continuous)) * Equiv.divLeft (q b') := by
    intro b b' β
    have h := hq β
    ext x
    have e : Λ _ _ ((levelPath (-1) β).map hΦ.continuous) =
        q b / q b' / Λ _ _ ((levelPath 1 β).map hΦ.continuous) := eq_div_of_mul_eq' h
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_mulLeft, Equiv.divLeft_apply,
      e, Equiv.Perm.inv_def, Equiv.divLeft_symm_apply]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc]
    ac_rfl
  obtain ⟨Ψ, h1, -, h3, h4⟩ := exists_extension_of_collar (L := Equiv.Perm H) hΦ hU hcut
    (τ := fun b => Equiv.divLeft (q b)) hΘ hτ
  have e1 : Ψ _ _ p = Equiv.mulLeft (Λ _ _ p) := h1 p hp
  have e2 : Ψ _ _ p = 1 := by
    rw [h4 p (Path.refl a) (SimplyConnectedSpace.paths_homotopic _ _), map_refl_of_mul h3]
  have h : (Equiv.mulLeft (Λ _ _ p) : Equiv.Perm H) 1 = (1 : Equiv.Perm H) 1 := by
    rw [← e1, e2]
  simpa using h

/-- **Families of homomorphisms on the complement of a collar in a simply connected space.**
Let `Φ` be an open embedding of `B × ℝ` into a simply connected space `X`, with `B` path
connected, and `U` an open set whose complement is the image of the height `0`.  Let `f u`, for
every point `u` of `U`, be a homomorphism from the fundamental group of `U` at `u` to a
commutative group, compatible with the changes of base point, and let `ip`, `im` be the push-offs
of `B` to the heights `1` and `-1`.  If for every element `g` of the fundamental group of `B`
the values of the family on the two push-offs of `g` are inverse to each other, then the family
is trivial. -/
theorem family_eq_one_of_collar [SimplyConnectedSpace X] [PathConnectedSpace B]
    (hΦ : IsOpenEmbedding Φ) (hU : IsOpen U) (hcut : Uᶜ = Φ '' {z : B × ℝ | z.2 = 0})
    (f : ∀ u : U, FundamentalGroup U u →* H)
    (hf : ∀ {u u' : U} (p : Path u u') (g : FundamentalGroup U u),
      f u' (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) = f u g)
    (ip im : C(B, U)) (hip : ∀ b, (ip b : X) = Φ (b, 1)) (him : ∀ b, (im b : X) = Φ (b, -1))
    (b₀ : B)
    (h : ∀ g : FundamentalGroup B b₀,
      f (im b₀) (FundamentalGroup.map im b₀ g) * f (ip b₀) (FundamentalGroup.map ip b₀ g) = 1)
    (u : U) (w : FundamentalGroup U u) : f u w = 1 := by
  classical
  obtain ⟨Λ, hmul, hhom, hloop⟩ := exists_pathFunction_of_family f hf
  -- the function on the paths of `X` inside `U`
  set Λ' : ∀ a b : X, Path a b → H := fun a b p =>
    if hp : ∀ t, p t ∈ U then Λ _ _ (p.subtypeMk hp) else 1 with hΛ'
  have hΛ'val : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ U),
      Λ' a b p = Λ _ _ (p.subtypeMk hp) := fun p hp => dif_pos hp
  have hcoc : IsCocycleOn U Λ' := by
    refine ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩
    · rw [hΛ'val _ (Path.trans_mem hp hq), hΛ'val p hp, hΛ'val q hq,
        Path.subtypeMk_trans p q hp hq, hmul]
    · rw [hΛ'val p hp, hΛ'val q hq]
      exact hhom _ _ hpq
  -- the product of the values on the two push-offs of a path of `B`
  set D : ∀ b b' : B, Path b b' → H := fun b b' β =>
    Λ _ _ (β.map im.continuous) * Λ _ _ (β.map ip.continuous) with hD
  have hDmul : ∀ {b b' b'' : B} (β : Path b b') (β' : Path b' b''),
      D _ _ (β.trans β') = D _ _ β * D _ _ β' := by
    intro b b' b'' β β'
    simp only [hD, Path.map_trans, hmul]
    ac_rfl
  have hDhom : ∀ {b b' : B} (β β' : Path b b'), β.Homotopic β' → D _ _ β = D _ _ β' := by
    intro b b' β β' hββ'
    simp only [hD]
    rw [hhom _ _ (hββ'.map im), hhom _ _ (hββ'.map ip)]
  have hDloop : ∀ l : Path b₀ b₀, D _ _ l = 1 := by
    intro l
    simp only [hD]
    rw [hloop, hloop]
    exact h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))
  -- the potential of this function
  set β₀ : ∀ b : B, Path b₀ b := fun b => PathConnectedSpace.somePath b₀ b with hβ₀
  have hkey : ∀ {b b' : B} (β : Path b b'), D _ _ (β₀ b) * D _ _ β = D _ _ (β₀ b') := by
    intro b b' β
    have hh : ((β₀ b).trans β).Homotopic ((((β₀ b).trans β).trans (β₀ b').symm).trans (β₀ b')) := by
      rw [← Path.Homotopic.Quotient.eq]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
    rw [← hDmul, hDhom _ _ hh, hDmul, hDloop, one_mul]
  have hq : ∀ {b b' : B} (β : Path b b'),
      Λ' _ _ ((levelPath (-1) β).map hΦ.continuous) * Λ' _ _ ((levelPath 1 β).map hΦ.continuous) =
        (D _ _ (β₀ b))⁻¹ / (D _ _ (β₀ b'))⁻¹ := by
    intro b b' β
    have hm : ∀ t, ((levelPath (-1) β).map hΦ.continuous) t ∈ U := fun t => by
      have e : ((levelPath (-1) β).map hΦ.continuous) t = im (β t) := (him (β t)).symm
      rw [e]
      exact (im (β t)).2
    have hp : ∀ t, ((levelPath 1 β).map hΦ.continuous) t ∈ U := fun t => by
      have e : ((levelPath 1 β).map hΦ.continuous) t = ip (β t) := (hip (β t)).symm
      rw [e]
      exact (ip (β t)).2
    have em : Λ _ _ (((levelPath (-1) β).map hΦ.continuous).subtypeMk hm) =
        Λ _ _ (β.map im.continuous) :=
      congr_of_forall_eq Λ _ _ fun t =>
        Subtype.ext (show Φ (β t, -1) = (im (β t) : X) from (him (β t)).symm)
    have ep : Λ _ _ (((levelPath 1 β).map hΦ.continuous).subtypeMk hp) =
        Λ _ _ (β.map ip.continuous) :=
      congr_of_forall_eq Λ _ _ fun t =>
        Subtype.ext (show Φ (β t, 1) = (ip (β t) : X) from (hip (β t)).symm)
    rw [hΛ'val _ hm, hΛ'val _ hp, em, ep, ← hkey β]
    show D _ _ β = _
    rw [inv_div_inv, mul_div_cancel_left]
  -- the value on a loop of `U`
  obtain ⟨p, rfl⟩ : ∃ p : Path u u, w = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
    Quotient.inductionOn w fun p => ⟨p, rfl⟩
  have hpU : ∀ t, (p.map continuous_subtype_val) t ∈ U := fun t => (p t).2
  have hone := eq_one_of_collar_of_simplyConnected hΦ hU hcut hcoc (fun b => (D _ _ (β₀ b))⁻¹) hq
    (p.map continuous_subtype_val) hpU
  have e : Λ _ _ ((p.map continuous_subtype_val).subtypeMk hpU) = Λ _ _ p :=
    congr_of_forall_eq Λ _ _ fun t => rfl
  rw [hΛ'val _ hpU, e, hloop] at hone
  exact hone

end Collar

end VanKampen
