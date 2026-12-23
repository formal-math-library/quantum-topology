/-
Change of the marked column on a component of the collapsed complex of a grid diagram.
-/
import Canon.Lemmas.Grid.Torsion.ArcOp
import Canon.Lemmas.Grid.Torsion.CollapseBasic
import Canon.Lemmas.Grid.Torsion.OneX
import Canon.Lemmas.Homology.MonomialDivision

/-!
# Change of marks

On the associated graded grid complex the variables of two columns of one component are
homotopic, by a sum of the counts of rectangles with one `X`.  Hence the collapsed homology does
not depend on the column that marks a component, and the identification commutes with the common
variable, with the operators counting one `X` on unions of components and with the operators of
cell weights.

## Main results

* `Grid.exists_linearEquiv_swapQuotient`: quotients by two homotopic relations that are injective
  modulo a common invariant submodule have isomorphic homology, naturally in homotopy commuting
  operators.
* `Grid.Diagram.exists_linearEquiv_markChange_cellMap`: the change of marks.
-/

open MonomialGenerators

namespace Grid

section Swap

variable {C : Type*} [AddCommGroup C] [Module (ZMod 2) C]

/-- A cycle `z` modulo `J + x C` has a `q` with `d z + x q` in `J`; then `q` is a cycle modulo
`J`, and `z + H q` is a cycle modulo `J + x' C` with the same `q`. -/
private theorem exists_swapRepresentative {d x x' H : Module.End (ZMod 2) C}
    {J K : Submodule (ZMod 2) C} (hK : K = J ⊔ LinearMap.range x) (hKd : K ≤ K.comap d)
    (hdd : ∀ c, d (d c) = 0) (hJd : J ≤ J.comap d) (hJH : J ≤ J.comap H)
    (hxd : ∀ c, d (x c) = x (d c)) (hH : ∀ c, d (H c) + H (d c) = x c + x' c)
    (hx : ∀ c, x c ∈ J → c ∈ J) (z : C)
    (hz : K.mapQ K d hKd (Submodule.Quotient.mk z) = 0) :
    ∃ q, d z + x q ∈ J ∧ d (z + H q) + x' q ∈ J ∧ d q ∈ J := by
  rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, hK, Submodule.mem_sup] at hz
  obtain ⟨j, hj, _, ⟨q, rfl⟩, e⟩ := hz
  have h : d z + x q ∈ J := by rwa [← e, add_assoc, ZModModule.add_self, add_zero]
  have hdq : d q ∈ J := hx _ (by
    have h1 := hJd h
    rwa [Submodule.mem_comap, map_add, hdd, zero_add, hxd] at h1)
  refine ⟨q, h, ?_, hdq⟩
  have h2 : d (z + H q) + x' q = (d z + x q) + H (d q) := by
    have h3 : d (H q) = x q + x' q + H (d q) := by
      rw [← hH q, add_assoc, ZModModule.add_self, add_zero]
    rw [map_add, h3]
    have : d z + (x q + x' q + H (d q)) + x' q =
        d z + x q + H (d q) + (x' q + x' q) := by abel
    rw [this, ZModModule.add_self, add_zero]
  rw [h2]
  exact J.add_mem h (hJH hdq)

/-- One direction of the comparison of the quotients by `J + x C` and `J + x' C` for homotopic
`x` and `x'`: the class of `z` goes to the class of `z + H q`, where `d z + x q` lies in `J`. -/
theorem exists_swapQuotientMap {d x x' H : Module.End (ZMod 2) C}
    {J K K' : Submodule (ZMod 2) C} (hK : K = J ⊔ LinearMap.range x)
    (hK' : K' = J ⊔ LinearMap.range x') (hKd : K ≤ K.comap d) (hK'd : K' ≤ K'.comap d)
    (hdd : ∀ c, d (d c) = 0) (hJd : J ≤ J.comap d) (hJH : J ≤ J.comap H)
    (hxd : ∀ c, d (x c) = x (d c)) (hH : ∀ c, d (H c) + H (d c) = x c + x' c)
    (hx : ∀ c, x c ∈ J → c ∈ J) :
    ∃ F : endHomology (K.mapQ K d hKd) →ₗ[ZMod 2] endHomology (K'.mapQ K' d hK'd),
      ∀ (z q : C), d z + x q ∈ J → ∀ hz : K.mapQ K d hKd (Submodule.Quotient.mk z) = 0,
        ∃ hz' : K'.mapQ K' d hK'd (Submodule.Quotient.mk (z + H q)) = 0,
          F (Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hz⟩) =
            Submodule.Quotient.mk ⟨Submodule.Quotient.mk (z + H q), hz'⟩ := by
  set W : Submodule (ZMod 2) (C × C) :=
    J.comap (d ∘ₗ LinearMap.fst (ZMod 2) C C + x ∘ₗ LinearMap.snd (ZMod 2) C C)
  have hWz : ∀ w : W, d w.1.1 + x w.1.2 ∈ J := fun w => w.2
  have hdq : ∀ z q, d z + x q ∈ J → d q ∈ J := fun z q h => by
    refine hx _ ?_
    have h1 := hJd h
    rwa [Submodule.mem_comap, map_add, hdd, zero_add, hxd] at h1
  have hcyc : ∀ z q, d z + x q ∈ J →
      K.mapQ K d hKd (Submodule.Quotient.mk z) = 0 := fun z q h => by
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, hK]
    have := Submodule.add_mem_sup h (LinearMap.mem_range_self x q)
    rwa [add_assoc, ZModModule.add_self, add_zero] at this
  have hcyc' : ∀ z q, d z + x q ∈ J →
      K'.mapQ K' d hK'd (Submodule.Quotient.mk (z + H q)) = 0 := fun z q h => by
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, hK']
    have h1 := Submodule.add_mem_sup (J.add_mem h (hJH (hdq z q h)))
      (LinearMap.mem_range_self x' q)
    have h2 : d (z + H q) = d z + x q + H (d q) + x' q := by
      have h3 : d (H q) = x q + x' q + H (d q) := by
        rw [← hH q, add_assoc, ZModModule.add_self, add_zero]
      rw [map_add, h3]
      abel
    rwa [h2]
  let π : W →ₗ[ZMod 2] endHomology (K.mapQ K d hKd) :=
    Submodule.mkQ _ ∘ₗ (K.mkQ ∘ₗ LinearMap.fst (ZMod 2) C C ∘ₗ W.subtype).codRestrict _
      fun w => hcyc _ _ (hWz w)
  let g : W →ₗ[ZMod 2] endHomology (K'.mapQ K' d hK'd) :=
    Submodule.mkQ _ ∘ₗ (K'.mkQ ∘ₗ (LinearMap.fst (ZMod 2) C C +
      H ∘ₗ LinearMap.snd (ZMod 2) C C) ∘ₗ W.subtype).codRestrict _
      fun w => hcyc' _ _ (hWz w)
  have hsurj : Function.Surjective π := by
    intro y
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h := hy
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at h
    rw [hK, Submodule.mem_sup] at h
    obtain ⟨j, hj, _, ⟨q, rfl⟩, e⟩ := h
    refine ⟨⟨(z, q), ?_⟩, rfl⟩
    show d z + x q ∈ J
    rwa [← e, add_assoc, ZModModule.add_self, add_zero]
  have hker : LinearMap.ker π ≤ LinearMap.ker g := by
    rintro ⟨⟨z, q⟩, hw⟩ hπ
    replace hw : d z + x q ∈ J := hw
    have h : K.mkQ z ∈ LinearMap.range (K.mapQ K d hKd) := by
      have h0 : (Submodule.mkQ _) (⟨K.mkQ z, hcyc z q hw⟩ : LinearMap.ker (K.mapQ K d hKd)) =
          (0 : endHomology (K.mapQ K d hKd)) := LinearMap.mem_ker.1 hπ
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact h0
    obtain ⟨y, hy⟩ := h
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      ZModModule.sub_eq_add, hK, Submodule.mem_sup] at hy
    obtain ⟨j, hj, _, ⟨e, rfl⟩, he⟩ := hy
    have hz : z = j + x e + d u := by
      rw [he, add_comm (d u), add_assoc, ZModModule.add_self, add_zero]
    have hq : q + d e ∈ J := by
      refine hx _ ?_
      have h1 := J.add_mem hw (hJd hj)
      have h2 : x (q + d e) = d z + x q + d j := by
        rw [hz, map_add, map_add, map_add, hdd, add_zero, hxd]
        have : d j + x (d e) + x q + d j = x q + x (d e) + (d j + d j) := by abel
        rw [this, ZModModule.add_self, add_zero]
      rwa [h2]
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨K'.mkQ (u + H e), ?_⟩
    show K'.mapQ K' d hK'd (Submodule.Quotient.mk (u + H e)) = K'.mkQ (z + H q)
    rw [Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      ZModModule.sub_eq_add, hK']
    have h3 : d (H e) = x e + x' e + H (d e) := by
      rw [← hH e, add_assoc, ZModModule.add_self, add_zero]
    have h4 : d (u + H e) + (z + H q) = j + H (q + d e) + x' e := by
      rw [hz, map_add d, map_add H, h3]
      have : d u + (x e + x' e + H (d e)) + (j + x e + d u + H q) =
          j + (H q + H (d e)) + x' e + (d u + d u) + (x e + x e) := by abel
      rw [this, ZModModule.add_self, ZModModule.add_self, add_zero, add_zero]
    rw [h4]
    exact Submodule.add_mem_sup (J.add_mem hj (hJH hq)) (LinearMap.mem_range_self x' e)
  refine ⟨(LinearMap.ker π).liftQ g hker ∘ₗ
    (π.quotKerEquivOfSurjective hsurj).symm.toLinearMap, fun z q h hz => ⟨hcyc' z q h, ?_⟩⟩
  have hπ : Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hz⟩ =
      π.quotKerEquivOfSurjective hsurj (Submodule.Quotient.mk ⟨(z, q), h⟩) :=
    (LinearMap.quotKerEquivOfSurjective_apply_mk π hsurj ⟨(z, q), h⟩).symm
  rw [LinearMap.comp_apply, hπ, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

/-- **Quotients by homotopic relations.** Let `x` and `x'` be chain endomorphisms, injective
modulo the invariant submodule `J`, and `H` a homotopy between them preserving `J`.  The
homologies of the quotients by `J + x C` and `J + x' C` are isomorphic, and the isomorphism
commutes with the maps induced by chain maps that commute with `x`, with `x'` and, up to
homotopy, with `H`. -/
theorem exists_linearEquiv_swapQuotient {d x x' H : Module.End (ZMod 2) C}
    {J K K' : Submodule (ZMod 2) C} (hK : K = J ⊔ LinearMap.range x)
    (hK' : K' = J ⊔ LinearMap.range x') (hKd : K ≤ K.comap d) (hK'd : K' ≤ K'.comap d)
    (hdd : ∀ c, d (d c) = 0) (hJd : J ≤ J.comap d) (hJH : J ≤ J.comap H)
    (hxd : ∀ c, d (x c) = x (d c)) (hx'd : ∀ c, d (x' c) = x' (d c))
    (hH : ∀ c, d (H c) + H (d c) = x c + x' c)
    (hx : ∀ c, x c ∈ J → c ∈ J) (hx' : ∀ c, x' c ∈ J → c ∈ J) :
    ∃ e : endHomology (K.mapQ K d hKd) ≃ₗ[ZMod 2] endHomology (K'.mapQ K' d hK'd),
      ∀ φ L : Module.End (ZMod 2) C, (∀ c, φ (x c) = x (φ c)) →
        J ≤ J.comap φ → J ≤ J.comap L → (∀ c, d (φ c) + φ (d c) ∈ J) →
        (∀ c, φ (H c) + H (φ c) + d (L c) + L (d c) ∈ J) →
        ∀ (F : Module.End (ZMod 2) (endHomology (K.mapQ K d hKd)))
          (F' : Module.End (ZMod 2) (endHomology (K'.mapQ K' d hK'd))),
          (∀ z hz, ∃ hz', F (Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hz⟩) =
            Submodule.Quotient.mk ⟨Submodule.Quotient.mk (φ z), hz'⟩) →
          (∀ z hz, ∃ hz', F' (Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hz⟩) =
            Submodule.Quotient.mk ⟨Submodule.Quotient.mk (φ z), hz'⟩) →
          ∀ y, e (F y) = F' (e y) := by
  have hH' : ∀ c, d (H c) + H (d c) = x' c + x c := fun c => by rw [hH, add_comm]
  obtain ⟨A, hA⟩ := exists_swapQuotientMap hK hK' hKd hK'd hdd hJd hJH hxd hH hx
  obtain ⟨B, hB⟩ := exists_swapQuotientMap hK' hK hK'd hKd hdd hJd hJH hx'd hH' hx'
  have hrep := exists_swapRepresentative hK hKd hdd hJd hJH hxd hH hx
  have hrep' := exists_swapRepresentative hK' hK'd hdd hJd hJH hx'd hH' hx'
  have hBA : B ∘ₗ A = LinearMap.id := LinearMap.ext fun y => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨q, h, h', -⟩ := hrep z hy
    obtain ⟨h1, e1⟩ := hA z q h hy
    obtain ⟨h2, e2⟩ := hB _ q h' h1
    rw [LinearMap.comp_apply, e1, e2, LinearMap.id_apply]
    congr 2
    rw [add_assoc, ZModModule.add_self, add_zero]
  have hAB : A ∘ₗ B = LinearMap.id := LinearMap.ext fun y => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨q, h, h', -⟩ := hrep' z hy
    obtain ⟨h1, e1⟩ := hB z q h hy
    obtain ⟨h2, e2⟩ := hA _ q h' h1
    rw [LinearMap.comp_apply, e1, e2, LinearMap.id_apply]
    congr 2
    rw [add_assoc, ZModModule.add_self, add_zero]
  refine ⟨LinearEquiv.ofLinearMap A B hAB hBA, fun φ L hφx hJφ hJL hφd hφH F F' hF hF' y => ?_⟩
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨q, h, -, hdq⟩ := hrep z hy
  obtain ⟨h1, e1⟩ := hF z hy
  have hφq : d (φ z) + x (φ q) ∈ J := by
    have h3 : d (φ z) + x (φ q) = φ (d z + x q) + (d (φ z) + φ (d z)) := by
      rw [map_add, hφx]
      have : φ (d z) + x (φ q) + (d (φ z) + φ (d z)) =
          d (φ z) + x (φ q) + (φ (d z) + φ (d z)) := by abel
      rw [this, ZModModule.add_self, add_zero]
    rw [h3]
    exact J.add_mem (hJφ h) (hφd z)
  obtain ⟨h2, e2⟩ := hA _ _ hφq h1
  obtain ⟨h4, e4⟩ := hA z q h hy
  obtain ⟨h5, e5⟩ := hF' _ h4
  show A _ = F' (A _)
  rw [e1, e2, e4, e5, Submodule.Quotient.eq]
  refine ⟨Submodule.Quotient.mk (L q), ?_⟩
  show K'.mapQ K' d hK'd (Submodule.Quotient.mk (L q)) =
    Submodule.Quotient.mk (φ z + H (φ q)) - Submodule.Quotient.mk (φ (z + H q))
  rw [Submodule.mapQ_apply, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq,
    ZModModule.sub_eq_add, ZModModule.sub_eq_add, hK']
  refine Submodule.mem_sup_left ?_
  have h6 : d (L q) + (φ z + H (φ q) + φ (z + H q)) =
      (φ (H q) + H (φ q) + d (L q) + L (d q)) + L (d q) := by
    rw [map_add]
    have : d (L q) + (φ z + H (φ q) + (φ z + φ (H q))) =
        φ (H q) + H (φ q) + d (L q) + (φ z + φ z) := by abel
    rw [this, ZModModule.add_self, add_zero, add_assoc _ (L (d q)) (L (d q)),
      ZModModule.add_self, add_zero]
  rw [h6]
  exact J.add_mem (hφH q) (hJL hdq)

end Swap

namespace Diagram

variable {n l : ℕ} (G : Diagram n)

/-- The operators of one column as weighted chain operators without `X` in the other columns. -/
private theorem weighted_eq_countOp (q : Fin n) :
    G.weightedChainOp (ZMod 2) (Finset.univ.erase q)
        (fun r => 1 + (r.rect.chain (q, G.X q) : ZMod 2)) (fun _ => True) RectB.chain =
      G.countOp (ZMod 2) ∅ 0 ∧
    G.weightedChainOp (ZMod 2) (Finset.univ.erase q)
        (fun r => (r.rect.chain (q, G.X q) : ZMod 2)) (fun _ => True) RectB.chain =
      G.countOp (ZMod 2) ∅ (Pi.single q 1) ∧
    ∀ c : Fin n × Fin n → ZMod 2, G.weightedChainOp (ZMod 2) (Finset.univ.erase q)
        (fun r => chainWeight c r.rect.chain * (1 + (r.rect.chain (q, G.X q) : ZMod 2)))
        (fun _ => True) RectB.chain =
      G.cellOp ∅ c := by
  classical
  have key : ∀ (r : EmptyRectB n) (m : Fin n → ℕ) (a : ZMod 2),
      (a * (1 + (r.rect.chain (q, G.X q) : ZMod 2))) •
          G.chainTermOn (ZMod 2) (Finset.univ.erase q) m r.rect.chain r.tgt =
        a • (if G.ChainCond ∅ 0 r.rect.chain then
          Finsupp.single (r.tgt, m + G.chainExponent r.rect.chain) 1 else 0) ∧
      (r.rect.chain (q, G.X q) : ZMod 2) •
          G.chainTermOn (ZMod 2) (Finset.univ.erase q) m r.rect.chain r.tgt =
        if G.ChainCond ∅ (Pi.single q 1) r.rect.chain then
          Finsupp.single (r.tgt, m + G.chainExponent r.rect.chain) 1 else 0 := by
    intro r m a
    unfold chainTermOn
    by_cases hB : ∀ c ∈ Finset.univ.erase q, r.rect.chain (c, G.X c) = 0
    · rw [if_pos hB]
      have hv : ∀ v : Fin n → ℤ, (∀ i, i ≠ q → v i = 0) →
          (G.ChainCond ∅ v r.rect.chain ↔ r.rect.chain (q, G.X q) = v q) := fun v hv =>
        ⟨fun h => congrFun h.1 q, fun h => ⟨funext fun i => by
          by_cases hi : i = q
          · rw [hi]; exact h
          · rw [hv i hi]; exact hB i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩),
          fun i hi => absurd hi (Finset.notMem_empty i)⟩⟩
      rw [if_congr (hv 0 fun i _ => rfl) rfl rfl,
        if_congr (hv _ fun i hi => Pi.single_eq_of_ne hi 1) rfl rfl, Pi.single_eq_same]
      rcases r.rect.chain_eq_zero_or_eq_one (q, G.X q) with h | h <;>
        simp [h, CharTwo.add_self_eq_zero]
    · rw [if_neg hB, smul_zero, smul_zero]
      have hn : ∀ v : Fin n → ℤ, (∀ i, i ≠ q → v i = 0) →
          ¬ G.ChainCond ∅ v r.rect.chain := fun v hv h =>
        hB fun c hc => (congrFun h.1 c).trans (hv c (Finset.mem_erase.1 hc).1)
      rw [if_neg (hn 0 fun i _ => rfl), if_neg (hn _ fun i hi => Pi.single_eq_of_ne hi 1),
        smul_zero]
      exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, fun c => ?_⟩ <;> refine lhom_ext_single_one fun x m => ?_
  · rw [weightedChainOp_single, countOp_single, one_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [if_pos trivial]
    simpa using (key r m 1).1
  · rw [weightedChainOp_single, countOp_single, one_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [if_pos trivial]
    exact (key r m 1).2
  · rw [weightedChainOp_single, cellOp, markOp_single]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [if_pos trivial, if_pos trivial, markTerm_eq_ite]
    exact (key r m _).1

/-- A weight without cells in the column and the row of one `X` commutes up to homotopy with the
count of the rectangles with that `X`. -/
private theorem exists_cellOp_single_homotopy {c : Fin n × Fin n → ZMod 2} {q : Fin n}
    (hrow : ∀ i, c (i, G.X q) = 0) (hcol : ∀ j, c (q, j) = 0) :
    ∃ L : Module.End (ZMod 2) (Gens n),
      (∀ j, L ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) j = mulVar (ZMod 2) _ j ∘ₗ L) ∧
      ∀ z, G.cellOp ∅ c (G.countOp (ZMod 2) ∅ (Pi.single q 1) z) +
        G.countOp (ZMod 2) ∅ (Pi.single q 1) (G.cellOp ∅ c z) +
        G.countOp (ZMod 2) ∅ 0 (L z) + L (G.countOp (ZMod 2) ∅ 0 z) = 0 := by
  classical
  obtain ⟨h0, h1, hc⟩ := G.weighted_eq_countOp q
  refine ⟨G.weightedChainOp (ZMod 2) (Finset.univ.erase q)
    (fun r => chainWeight c r.rect.chain * (r.rect.chain (q, G.X q) : ZMod 2))
    (fun _ => True) RectB.chain, fun j => (G.mulVar_comp_weightedChainOp _ _ _ _ j).symm,
    fun z => ?_⟩
  rw [← h0, ← h1, ← hc c]
  simp only [← LinearMap.comp_apply, ← LinearMap.add_apply]
  refine LinearMap.congr_fun (g := (0 : Module.End (ZMod 2) (Gens n)))
    (lhom_ext_single_one fun x m => ?_) z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    G.weightedChainOp_weightedChainOp_single _ _ _ _ _ _ _ (fun r _ p => r.chain_nonneg p)
      (fun r _ p => r.chain_nonneg p), and_self, if_true, ← Finset.sum_add_distrib, ← add_smul]
  have key := sum_juxt_of_add_self (fun g : Gens n => ZModModule.add_self g)
    (fun C y => (chainWeight c C * (C (q, G.X q) : ZMod 2)) •
      G.chainTermOn (ZMod 2) (Finset.univ.erase q) m C y) x
  refine Eq.trans (Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_)
    (key.trans (Finset.sum_eq_zero fun i _ => ?_))
  · change _ = (chainWeight c (r₁.rect.chain + r₂.rect.chain) *
      ((r₁.rect.chain (q, G.X q) + r₂.rect.chain (q, G.X q) : ℤ) : ZMod 2)) •
        G.chainTermOn (ZMod 2) (Finset.univ.erase q) m (r₁.rect.chain + r₂.rect.chain) r₂.tgt
    rw [chainWeight_add, Int.cast_add]
    congr 1
    generalize chainWeight c r₁.rect.chain = u, chainWeight c r₂.rect.chain = v,
      (r₁.rect.chain (q, G.X q) : ZMod 2) = a, (r₂.rect.chain (q, G.X q) : ZMod 2) = b
    revert u v a b
    decide
  · have hn := G.two_le_of_column q
    have hH : chainWeight c (hAnnulus i (finRotate n i)) *
        (hAnnulus i (finRotate n i) (q, G.X q) : ZMod 2) = 0 := by
      rw [hAnnulus_finRotate_apply hn]
      split_ifs with h
      · subst h
        refine mul_eq_zero_of_left (Finset.sum_eq_zero fun p _ => ?_) _
        rw [hAnnulus_finRotate_apply hn]
        split_ifs with h
        · rw [show p = (p.1, G.X q) from Prod.ext rfl h, hrow, zero_mul]
        · simp
      · simp
    have hV : chainWeight c (vAnnulus i (finRotate n i)) *
        (vAnnulus i (finRotate n i) (q, G.X q) : ZMod 2) = 0 := by
      rw [vAnnulus_finRotate_apply hn]
      split_ifs with h
      · subst h
        refine mul_eq_zero_of_left (Finset.sum_eq_zero fun p _ => ?_) _
        rw [vAnnulus_finRotate_apply hn]
        split_ifs with h
        · rw [show p = (q, p.2) from Prod.ext h rfl, hcol, zero_mul]
        · simp
      · simp
    rw [hH, hV, zero_smul, zero_smul, add_zero]

/-- For two columns of one component there is a homotopy between their variables that commutes
with the variables and, up to homotopy, with the counts of rectangles with one `X` and with the
counts weighted by cells off the path between the columns, which attain all parities. -/
private theorem exists_homotopy {a b : Fin n} (h : G.comp a = G.comp b) :
    ∃ H : Module.End (ZMod 2) (Gens n),
      (∀ z, G.countOp (ZMod 2) ∅ 0 (H z) + H (G.countOp (ZMod 2) ∅ 0 z) =
        mulVar (ZMod 2) _ a z + mulVar (ZMod 2) _ b z) ∧
      (∀ j z, H (mulVar (ZMod 2) _ j z) = mulVar (ZMod 2) _ j (H z)) ∧
      (∀ {q : ℕ} (k : Fin (q + 1) → Fin n), collapseRel k ≤ (collapseRel k).comap H) ∧
      (∀ D : Finset (Fin n), ∃ L : Module.End (ZMod 2) (Gens n),
        (∀ {q : ℕ} (k : Fin (q + 1) → Fin n), collapseRel k ≤ (collapseRel k).comap L) ∧
        ∀ z, G.oneXOp D (H z) + H (G.oneXOp D z) + G.countOp (ZMod 2) ∅ 0 (L z) +
          L (G.countOp (ZMod 2) ∅ 0 z) = 0) ∧
      ∀ w : Fin n × Fin n, ∃ (w' : Fin n × Fin n) (L : Module.End (ZMod 2) (Gens n)),
        G.cellParity (Pi.single w' 1) = G.cellParity (Pi.single w 1) ∧
        (∀ {q : ℕ} (k : Fin (q + 1) → Fin n), collapseRel k ≤ (collapseRel k).comap L) ∧
        ∀ z, G.cellOp ∅ (Pi.single w' 1) (H z) + H (G.cellOp ∅ (Pi.single w' 1) z) +
          G.countOp (ZMod 2) ∅ 0 (L z) + L (G.countOp (ZMod 2) ∅ 0 z) = 0 := by
  classical
  -- the least number of steps, so that the path does not return to `a`
  have hex := (G.comp_eq_comp_iff.1 h).exists_nat_pow_eq
  let T := Nat.find hex
  have hT : (G.next ^ T) a = b := Nat.find_spec hex
  let p : ℕ → Fin n := fun s => (G.next ^ (s + 1)) a
  have hpa : ∀ s < T, p s ≠ a := fun s hs he => by
    refine Nat.find_min hex (show T - (s + 1) < T by omega) ?_
    conv_lhs => rw [← he]
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (show s + 1 ≤ T by omega), hT]
  let rep : Fin n → Fin n := fun i => if G.comp i = G.comp a then a else i
  have hrep : ∀ i, G.comp (rep i) = G.comp i := fun i => by
    simp only [rep]
    split_ifs with hi
    · exact hi.symm
    · rfl
  have hrepp : ∀ i, ∀ s < T, rep i ≠ p s := fun i s hs => by
    simp only [rep]
    split_ifs with hi
    · exact (hpa s hs).symm
    · exact fun he => hi (he ▸ G.comp_pow_next (s + 1) a)
  refine ⟨∑ s ∈ Finset.range T, G.countOp (ZMod 2) ∅ (Pi.single (p s) 1), fun z => ?_,
    fun j z => ?_, fun k z hz => ?_, fun D => ⟨∑ c ∈ D, ∑ s ∈ Finset.range T,
      if c = p s then 0 else G.countOp (ZMod 2) ∅ (Pi.single c 1 + Pi.single (p s) 1),
      fun k z hz => ?_, fun z => ?_⟩, fun w => ?_⟩
  · have h1 := LinearMap.congr_fun (G.countOp_homotopy_sum (k := ZMod 2) ∅ a T) z
    simpa [blockedMulVar, hT] using h1
  · rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun s _ => (LinearMap.congr_fun
      (G.mulVar_comp_countOp (k := ZMod 2) ∅ (Pi.single (p s) 1) j) z).symm
  · rw [Submodule.mem_comap, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun s _ => G.collapseRel_le_comap_countOp k _ hz
  · rw [Submodule.mem_comap, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    by_cases hs : c = p s
    · rw [if_pos hs]
      exact zero_mem _
    · rw [if_neg hs]
      exact G.collapseRel_le_comap_countOp k _ hz
  · simp only [oneXOp, LinearMap.sum_apply, map_sum]
    rw [Finset.sum_comm (s := Finset.range T) (t := D), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : c = p s
    · subst hs
      simp [ZModModule.add_self]
    · have h := LinearMap.congr_fun (G.countOp_single_comp_single_add hs) z
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
      rw [if_neg hs]
      refine Eq.trans ?_ h
      abel
  · set w' : Fin n × Fin n := (rep w.1, G.X (rep (G.X.symm w.2)))
    have hw : ∀ s : Fin T, ∃ L : Module.End (ZMod 2) (Gens n),
        (∀ j, L ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) j = mulVar (ZMod 2) _ j ∘ₗ L) ∧
        ∀ z, G.cellOp ∅ (Pi.single w' 1) (G.countOp (ZMod 2) ∅ (Pi.single (p s) 1) z) +
          G.countOp (ZMod 2) ∅ (Pi.single (p s) 1) (G.cellOp ∅ (Pi.single w' 1) z) +
          G.countOp (ZMod 2) ∅ 0 (L z) + L (G.countOp (ZMod 2) ∅ 0 z) = 0 := fun s =>
      G.exists_cellOp_single_homotopy
        (fun i => Pi.single_eq_of_ne (fun he => hrepp (G.X.symm w.2) s s.isLt
          (G.X.injective (congrArg Prod.snd he).symm)) _)
        (fun j => Pi.single_eq_of_ne (fun he => hrepp w.1 s s.isLt
          (congrArg Prod.fst he).symm) _)
    choose L hLU hL using hw
    refine ⟨w', ∑ s, L s, funext fun u => ?_, fun k z hz => ?_, fun z => ?_⟩
    · simp [cellParity, Pi.single_apply, w', hrep]
    · rw [Submodule.mem_comap, LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun s _ =>
        collapseRel_le_comap (L s) (fun t => hLU s (k t)) hz
    · simp only [LinearMap.sum_apply, map_sum]
      rw [← Fin.sum_univ_eq_sum_range (fun s => G.cellOp ∅ (Pi.single w' 1)
          (G.countOp (ZMod 2) ∅ (Pi.single (p s) 1) z)),
        ← Fin.sum_univ_eq_sum_range (fun s => G.countOp (ZMod 2) ∅ (Pi.single (p s) 1)
          (G.cellOp ∅ (Pi.single w' 1) z)), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun s _ => hL s z

/-- The conclusion of the change of marks. -/
private def MarkEquivalent (m m' : Fin (l + 1) → Fin n) : Prop :=
  ∃ e : G.collapsedHomology m ≃ₗ[ZMod 2] G.collapsedHomology m',
    (∀ x, e (G.collapsedVar m x) = G.collapsedVar m' (e x)) ∧
    (∀ D : Finset (Fin n), (∀ c, c ∈ D ↔ G.next c ∈ D) → ∀ F F',
      IsInduced G m G m (G.oneXOp D) F → IsInduced G m' G m' (G.oneXOp D) F' →
        ∀ x, e (F x) = F' (e x)) ∧
    ∀ c x, e (G.cellMap m c x) = G.cellMap m' c (e x)

/-- The common variable is induced by the variable of every marked column. -/
private theorem isInduced_collapsedVar_mark (m : Fin (l + 1) → Fin n) (t : Fin (l + 1)) :
    IsInduced G m G m (mulVar (ZMod 2) _ (m t)) (G.collapsedVar m) := fun z hz => by
  obtain ⟨hz', he⟩ := G.isInduced_collapsedVar m z hz
  have hq : (Submodule.Quotient.mk (mulVar (ZMod 2) _ (m t) z) : Gens n ⧸ collapseRel m) =
      Submodule.Quotient.mk (mulVar (ZMod 2) _ (m 0) z) := by
    rw [Submodule.Quotient.eq, ZModModule.sub_eq_add]
    exact mulVar_add_mulVar_mem_collapseRel m t 0 z
  refine ⟨by rw [hq]; exact hz', he.trans ?_⟩
  congr 2
  exact hq.symm

/-- Changing the mark of one component, there being no other. -/
private theorem markEquivalent_update_one (m : Fin (0 + 1) → Fin n) (i : Fin (0 + 1)) (a : Fin n)
    (ha : G.comp (m i) = G.comp a) : G.MarkEquivalent m (Function.update m i a) := by
  set m' := Function.update m i a
  obtain ⟨H, hH, hHU, hHJ, hL, hLc⟩ := G.exists_homotopy ha
  have hbot : ∀ k : Fin 1 → Fin n, collapseRel k = ⊥ := fun k => by
    refine le_bot_iff.1 (iSup_le fun t => ?_)
    rintro _ ⟨z, rfl⟩
    rw [Fin.eq_zero t, LinearMap.add_apply, ZModModule.add_self]
    exact zero_mem _
  obtain ⟨A, hA, -⟩ := G.existsUnique_isInduced m G m' LinearMap.id
    (by rw [hbot]; exact bot_le) (fun z => by simp)
  obtain ⟨B, hB, -⟩ := G.existsUnique_isInduced m' G m LinearMap.id
    (by rw [hbot]; exact bot_le) (fun z => by simp)
  have hBA := hB.comp hA
  have hAB := hA.comp hB
  rw [LinearMap.id_comp] at hBA hAB
  refine ⟨LinearEquiv.ofLinearMap A B (hAB.unique isInduced_id) (hBA.unique isInduced_id),
    fun y => ?_, fun D _ F F' hF hF' y => ?_, fun c y => ?_⟩
  · show (A ∘ₗ G.collapsedVar m) y = (G.collapsedVar m' ∘ₗ A) y
    refine LinearMap.congr_fun ?_ y
    have h1 := hA.comp (G.isInduced_collapsedVar_mark m i)
    have h2 := (G.isInduced_collapsedVar_mark m' i).comp hA
    rw [LinearMap.id_comp] at h1
    rw [LinearMap.comp_id] at h2
    refine h1.eq_of_homotopic h2 (H := H) (by rw [hbot]; exact bot_le) fun z => ?_
    simp only [m', Function.update_self, ZModModule.sub_eq_add]
    rw [← hH z, add_comm (H _), ZModModule.add_self]
    exact zero_mem _
  · have h1 := hA.comp hF
    have h2 := hF'.comp hA
    rw [LinearMap.id_comp] at h1
    rw [LinearMap.comp_id] at h2
    show (A ∘ₗ F) y = (F' ∘ₗ A) y
    exact LinearMap.congr_fun (h1.unique h2) y
  · have h1 := hA.comp (isInduced_cellMap (G := G) (m := m) c)
    have h2 := (isInduced_cellMap (G := G) (m := m') c).comp hA
    rw [LinearMap.id_comp] at h1
    rw [LinearMap.comp_id] at h2
    show (A ∘ₗ G.cellMap m c) y = (G.cellMap m' c ∘ₗ A) y
    exact LinearMap.congr_fun (h1.unique h2) y

/-- A map that commutes, for every cell, with the operator of some cell of the same parity
commutes with the operators of all cell weights. -/
private theorem map_cellMap_of_parity {m m' : Fin (l + 1) → Fin n}
    (hm : Function.Injective (G.comp ∘ m)) (hm' : Function.Injective (G.comp ∘ m'))
    (e : G.collapsedHomology m ≃ₗ[ZMod 2] G.collapsedHomology m')
    (h : ∀ w, ∃ w', G.cellParity (Pi.single w' 1) = G.cellParity (Pi.single w 1) ∧
      ∀ F F', IsInduced G m G m (G.cellOp ∅ (Pi.single w' 1)) F →
        IsInduced G m' G m' (G.cellOp ∅ (Pi.single w' 1)) F' → ∀ y, e (F y) = F' (e y))
    (c : Fin n × Fin n → ZMod 2) (y : G.collapsedHomology m) :
    e (G.cellMap m c y) = G.cellMap m' c (e y) := by
  have hsingle : ∀ w, e (G.cellMap m (Pi.single w 1) y) =
      G.cellMap m' (Pi.single w 1) (e y) := fun w => by
    obtain ⟨w', hpar, hw⟩ := h w
    rw [← cellMap_eq_of_cellParity_eq hm hpar, ← cellMap_eq_of_cellParity_eq hm' hpar]
    exact hw _ _ (isInduced_cellMap _) (isInduced_cellMap _) y
  rw [pi_eq_sum_univ' c]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hsingle]

/-- Changing the mark of one component, there being another. -/
private theorem markEquivalent_update_many (m : Fin ((l + 1) + 1) → Fin n)
    (hm : Function.Injective (G.comp ∘ m)) (i : Fin ((l + 1) + 1)) (a : Fin n)
    (ha : G.comp (m i) = G.comp a) : G.MarkEquivalent m (Function.update m i a) := by
  set m' := Function.update m i a
  obtain ⟨H, hH, hHU, hHJ, hL, hLc⟩ := G.exists_homotopy ha
  set k := m ∘ i.succAbove with hk
  have hk' : m' ∘ i.succAbove = k := funext fun t => by simp [m', k, Fin.succAbove_ne]
  have hrel : ∀ f : Fin (l + 1 + 1) → Fin n, f ∘ i.succAbove = k → collapseRel f =
      collapseRel k ⊔ LinearMap.range (mulVar (ZMod 2) (Equiv.Perm (Fin n)) (f i) +
        mulVar (ZMod 2) (Equiv.Perm (Fin n)) (k 0)) := fun f hf => by
    have h1 : collapseRel f = collapseRel (Fin.snoc k (f i)) := by
      refine collapseRel_eq_of_range_eq (Set.ext fun c => ?_)
      simp only [Fin.range_snoc, Set.mem_insert_iff, Set.mem_range, ← hf]
      constructor
      · rintro ⟨t, rfl⟩
        rcases Fin.eq_self_or_eq_succAbove i t with rfl | ⟨t, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨t, rfl⟩
      · rintro (rfl | ⟨t, rfl⟩) <;> exact ⟨_, rfl⟩
    rw [h1, collapseRel_eq_sup_last, Fin.snoc_comp_castSucc, Fin.snoc_last,
      ← Fin.castSucc_zero, Fin.snoc_castSucc]
  have hne : ∀ c, G.comp c = G.comp (m i) → ∀ t, k t ≠ c := fun c hc t e =>
    Fin.succAbove_ne i t (hm (show G.comp (m (i.succAbove t)) = G.comp (m i) by
      rw [← hc, ← e]; rfl))
  have hd : ∀ j z, G.countOp (ZMod 2) ∅ 0 (mulVar (ZMod 2) _ j z) =
      mulVar (ZMod 2) _ j (G.countOp (ZMod 2) ∅ 0 z) := fun j z =>
    (LinearMap.congr_fun (G.mulVar_comp_countOp (k := ZMod 2) ∅ 0 j) z).symm
  obtain ⟨e, he⟩ := exists_linearEquiv_swapQuotient
    (x := mulVar (ZMod 2) _ (m i) + mulVar (ZMod 2) _ (k 0))
    (x' := mulVar (ZMod 2) _ (m' i) + mulVar (ZMod 2) _ (k 0)) (H := H)
    (hrel m hk.symm) (hrel m' hk') (G.collapseRel_le_comap_countOp m 0)
    (G.collapseRel_le_comap_countOp m' 0)
    (fun c => LinearMap.congr_fun (G.countOp_zero_comp_self (k := ZMod 2) ∅) c)
    (G.collapseRel_le_comap_countOp k 0) (hHJ k)
    (fun c => by simp only [LinearMap.add_apply, map_add, hd])
    (fun c => by simp only [LinearMap.add_apply, map_add, hd])
    (fun c => by
      rw [hH, LinearMap.add_apply, LinearMap.add_apply, add_add_add_comm,
        ZModModule.add_self (mulVar (ZMod 2) _ (k 0) c), add_zero]
      simp [m'])
    (fun c hc => mem_collapseRel_of_mulVar_add_mem (hne _ rfl) 0 hc)
    (fun c hc => mem_collapseRel_of_mulVar_add_mem
      (hne _ (by simp [m', ha])) 0 hc)
  have hmc : ∀ (φ : Module.End (ZMod 2) (Gens n)),
      (∀ j z, φ (mulVar (ZMod 2) _ j z) = mulVar (ZMod 2) _ j (φ z)) → ∀ c,
      φ ((mulVar (ZMod 2) _ (m i) + mulVar (ZMod 2) _ (k 0) : Module.End _ _) c) =
        (mulVar (ZMod 2) _ (m i) + mulVar (ZMod 2) _ (k 0) : Module.End _ _) (φ c) :=
    fun φ hφ c => by simp only [LinearMap.add_apply, map_add, hφ]
  refine ⟨e, fun y => ?_, fun D hD F F' hF hF' y => ?_, fun c y => ?_⟩
  · refine he (mulVar (ZMod 2) _ (k 0)) 0 (hmc _ fun j z => ?_) ?_ ?_ (fun c => ?_)
      (fun c => ?_) _ _ ?_ ?_ y
    · exact LinearMap.congr_fun (mulVar_comp_mulVar_comm (k 0) j) z
    · exact collapseRel_le_comap _ fun t =>
        mulVar_comp_mulVar_comm (k 0) (k t)
    · intro c _
      simp
    · rw [hd, ZModModule.add_self]
      exact zero_mem _
    · rw [hHU, ZModModule.add_self]
      simp
    · exact G.isInduced_collapsedVar_mark m (i.succAbove 0)
    · rw [← congrFun hk' 0]
      exact G.isInduced_collapsedVar_mark m' (i.succAbove 0)
  · obtain ⟨L, hLJ, hL⟩ := hL D
    refine he (G.oneXOp D) L (hmc _ fun j z => ?_) (G.collapseRel_le_comap_oneXOp k D) (hLJ k)
      (fun c => ?_) (fun c => ?_) F F' hF hF' y
    · exact LinearMap.congr_fun (G.oneXOp_comp_mulVar D j) z
    · rw [G.oneXOp_apply_countOp hD, ZModModule.add_self]
      exact zero_mem _
    · rw [hL]
      exact zero_mem _
  · have hm' : Function.Injective (G.comp ∘ m') := by
      refine (funext fun t => ?_ : G.comp ∘ m' = G.comp ∘ m) ▸ hm
      by_cases ht : t = i
      · simp [m', ht, ha]
      · simp [m', ht]
    refine G.map_cellMap_of_parity hm hm' e (fun w => ?_) c y
    obtain ⟨w', L, hpar, hLJ, hL⟩ := hLc w
    refine ⟨w', hpar, fun F F' hF hF' y => ?_⟩
    refine he (G.cellOp ∅ (Pi.single w' 1)) L (hmc _ fun j z => ?_)
      (G.collapseRel_le_comap_cellOp k _) (hLJ k) (fun c => ?_) (fun c => ?_) F F' hF hF' y
    · exact LinearMap.congr_fun (G.cellOp_comp_mulVar _ j) z
    · rw [G.cellOp_apply_countOp, ZModModule.add_self]
      exact zero_mem _
    · rw [hL]
      exact zero_mem _

/-- Changing one mark within its component. -/
private theorem markEquivalent_update (m : Fin (l + 1) → Fin n)
    (hm : Function.Injective (G.comp ∘ m)) (i : Fin (l + 1)) (a : Fin n)
    (ha : G.comp (m i) = G.comp a) : G.MarkEquivalent m (Function.update m i a) := by
  cases l with
  | zero => exact G.markEquivalent_update_one m i a ha
  | succ l => exact G.markEquivalent_update_many m hm i a ha

/-- Changes of marks compose. -/
private theorem markEquivalent_trans {m k m' : Fin (l + 1) → Fin n}
    (h : G.MarkEquivalent m k) (h' : G.MarkEquivalent k m') : G.MarkEquivalent m m' := by
  obtain ⟨e, hev, heF, hec⟩ := h
  obtain ⟨e', hev', heF', hec'⟩ := h'
  refine ⟨e.trans e', fun x => ?_, fun D hD F F' hF hF' x => ?_, fun c x => ?_⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hev, hev']
  · obtain ⟨K, hK⟩ := G.exists_oneXOp_isInduced k hD
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, heF D hD F K hF hK,
      heF' D hD K F' hK hF']
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hec, hec']

/-- **Change of marks, with the cell weights.**  Two markings of the same components, one column
on each, give isomorphic collapsed homologies, compatibly with the common variable, with the
operators counting one `X` on a union of components and with the operators of cell weights. -/
theorem exists_linearEquiv_markChange_cellMap {m m' : Fin (l + 1) → Fin n}
    (hm : Function.Injective (G.comp ∘ m)) (hc : ∀ t, G.comp (m t) = G.comp (m' t)) :
    ∃ e : G.collapsedHomology m ≃ₗ[ZMod 2] G.collapsedHomology m',
      (∀ x, e (G.collapsedVar m x) = G.collapsedVar m' (e x)) ∧
      (∀ D : Finset (Fin n), (∀ c, c ∈ D ↔ G.next c ∈ D) → ∀ F F',
        IsInduced G m G m (G.oneXOp D) F → IsInduced G m' G m' (G.oneXOp D) F' →
          ∀ x, e (F x) = F' (e x)) ∧
      ∀ c x, e (G.cellMap m c x) = G.cellMap m' c (e x) := by
  suffices h : ∀ j ≤ l + 1, G.MarkEquivalent m fun t => if (t : ℕ) < j then m' t else m t by
    have h1 := h (l + 1) le_rfl
    rw [show (fun t : Fin (l + 1) => if (t : ℕ) < l + 1 then m' t else m t) = m' from
      funext fun t => if_pos t.isLt] at h1
    exact h1
  intro j hj
  induction j with
  | zero =>
    rw [show (fun t : Fin (l + 1) => if (t : ℕ) < 0 then m' t else m t) = m from
      funext fun t => if_neg (Nat.not_lt_zero _)]
    exact ⟨LinearEquiv.refl _ _, fun x => rfl,
      fun D _ F F' hF hF' => LinearMap.congr_fun (hF.unique hF'), fun c x => rfl⟩
  | succ j ih =>
    have hkc : G.comp ∘ (fun t : Fin (l + 1) => if (t : ℕ) < j then m' t else m t) =
        G.comp ∘ m := funext fun t => by
      simp only [Function.comp_apply]
      split_ifs
      · exact (hc t).symm
      · rfl
    have hupd : (fun t : Fin (l + 1) => if (t : ℕ) < j + 1 then m' t else m t) =
        Function.update (fun t : Fin (l + 1) => if (t : ℕ) < j then m' t else m t) ⟨j, hj⟩
          (m' ⟨j, hj⟩) := funext fun t => by
      by_cases ht : t = ⟨j, hj⟩
      · subst ht
        simp
      · have ht' : (t : ℕ) ≠ j := fun h => ht (Fin.ext h)
        rw [Function.update_of_ne ht]
        exact if_congr (by omega) rfl rfl
    rw [hupd]
    exact G.markEquivalent_trans (ih (Nat.le_of_succ_le hj))
      (G.markEquivalent_update _ (hkc ▸ hm) ⟨j, hj⟩ (m' ⟨j, hj⟩)
        ((congrFun hkc _).trans (hc _)))

end Diagram

end Grid
