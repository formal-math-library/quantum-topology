/-
Identity webs and digons of the sl_n foam 2-category of link homology.
-/
import Canon.FoamCategories.BulletHomology
import Canon.Lemmas.FurtherTheory.Foam.IdentityEnd
import Canon.Lemmas.FurtherTheory.FoamCategories.DigonPartitions
import Canon.Lemmas.FoamCategories.SymModel.BulletValues
import Canon.Lemmas.FoamCategories.SymModel.CyclicColouring

/-!
# Webs modulo `n` dots

* `FurtherTheory.eq_zero_of_smul_one_mem_bulletIdeal`: over a field of characteristic zero only the
  multiple zero of the identity of a sequence of labels vanishes in `nFoam•`. For labels `n` this is
  `FoamCat.SymModel.eq_zero_of_smul_one_mem_bulletIdeal`.
* `FurtherTheory.nonempty_bullet_digon_iso`: the decomposition of a digon in `nFoam•`.
-/

universe u

open PresentedBicategory Finsupp

namespace FurtherTheory

open FoamCat FoamCat.SymModel

/-- Only the multiple zero of the identity of a sequence of labels vanishes in `nFoam•`: the values
of its consequences in degree `0` are zero, as closed foams of negative degree vanish. -/
theorem eq_zero_of_smul_one_mem_bulletIdeal {k : Type u} [Field k] [CharZero k] {n : ℕ}
    {l : List ℕ} (hl : ∀ a ∈ l, 0 < a ∧ a ≤ n) {c : k}
    (hc : c • (1 : FoamCell k) ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (bulletFoamRel k n) (some l) [] []) : c = 0 := by
  let x : Fin n → k := fun i => (i : ℕ)
  have hx : Function.Injective x := fun i j h => Fin.ext (Nat.cast_injective h)
  have hv₀ : single [cyclicColouring n 0 l] (1 : k) ∈
      supported k k {p | IsPathState (succStep webSucc) webOk (some l) [] p} :=
    single_mem_supported k 1
      ⟨_, _, ⟨l, rfl, colours_cyclicColouring fun a ha => (hl a ha).2⟩, rfl, rfl⟩
  have hR (m : FoamCell k) (hm : m ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (foamRel k n) (some l) [] []) :
      stateOp (foamLoc x) (proj k FoamGen.degree 0 m) (single [cyclicColouring n 0 l] 1) = 0 :=
    stateOp_eq_zero_of_mem_ideal hx (proj_mem_ideal _ (fun o y z r hr _ =>
      (FoamHomogeneous.foamRel_homogeneous o y z r hr).imp fun _ hd => hd.mem) hm 0) hv₀
  have key : ∀ m ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
      (some l) [] [],
      stateOp (foamLoc x) (proj k FoamGen.degree 0 m) (single [cyclicColouring n 0 l] 1) = 0 :=
    fun m hm => by
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨u, v, a, b, ρ, α, β, (h | ⟨L, R, ho, rfl, rfl, rfl⟩) | h, hρ, hα, hβ, rfl⟩ := hm
      · exact hR _ (Submodule.subset_span ⟨u, v, a, b, ρ, α, β, Or.inl h, hρ, hα, hβ, rfl⟩)
      · refine stateOp_proj_bulletRel hv₀ (fun d hd m hm hdeg =>
          stateOp_eq_zero_of_mem_ideal (v := []) hx ?_ hv₀) ho (by simpa using hα)
            (by simpa using hβ)
        obtain ⟨-, -, hz⟩ := exists_closed_scalar_of_degree_le_zero hl hd.le hm hdeg
        simpa [FoamEq] using hz hd
      · exact hR _ (Submodule.subset_span ⟨u, v, a, b, ρ, α, β, Or.inr h, hρ, hα, hβ, rfl⟩)
    | zero => simp
    | add m m' _ _ ih ih' => rw [map_add, map_add, LinearMap.add_apply, ih, ih', add_zero]
    | smul a m _ ih => rw [map_smul, map_smul, LinearMap.smul_apply, ih, smul_zero]
  have h := key _ hc
  rw [map_smul, proj_of_mem one_mem_homogeneousPart, if_pos rfl, map_smul, LinearMap.smul_apply,
    stateOp_one, LinearMap.id_apply, smul_single, smul_eq_mul, mul_one] at h
  exact single_eq_zero.1 h

open CategoryTheory CategoryTheory.Bicategory FoamTwoCategory

/-- A web of `nFoam` has the same word in `nFoam•`. -/
theorem word_bulletWeb {k : Type u} [CommRing k] {n : ℕ} {x y : NFoamDiagrams k n} (f : x ⟶ y) :
    word (bulletWeb f) = word f :=
  rfl

/-- In `nFoam•` the digon with the edges `a` and `b` is the sum of identity webs over the partitions
`α` in the box of `b` rows and `a` columns, shifted by `a * b - 2 * |α|`, as in `nFoam`. -/
theorem nonempty_bullet_digon_iso {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ} {a b : ℕ}
    (hn : a + b ≤ n) (x : NFoamBulletDiagrams k n)
    (h : eraseObject (label x) = some (eraseZeros (L ++ [a + b] ++ R))) (g : x ⟶ x)
    (hg : word g = mergeWord L a b ++ splitWord L a b) :
    let o : NFoamBullet k n := FormalSums.of ⟨x⟩
    Nonempty ((Shifted.oneSum (Shifted.shift g 0) : o ⟶ o) ≅
      (⟨boxPartitions b a, fun α => Shifted.shift (𝟙 x) (a * b - 2 * ∑ i, (α.1 i : ℤ))⟩ :
        o ⟶ o)) := by
  let y : NFoamDiagrams k n := obj (label x)
  let F : ((sumsOf y : NFoam k n) ⟶ sumsOf y) ⥤ (bulletObj (sumsOf y) ⟶ bulletObj (sumsOf y)) :=
    (bulletShifted (sumsOf y) (sumsOf y)).mapMat_
  have h₁ : bulletWeb (𝟙 y) = 𝟙 x :=
    word_injective ((word_bulletWeb _).trans ((word_id _).trans (word_id _).symm))
  obtain ⟨g, rfl⟩ : ∃ g' : y ⟶ y, bulletWeb g' = g :=
    (exists_word_eq (a := y) (b := y) (word g) (wordAct_word g)).imp fun _ h => word_injective h
  obtain ⟨e⟩ := nonempty_digon_iso hn y h g ((word_bulletWeb g).symm.trans hg)
  exact h₁ ▸ ⟨F.mapIso e⟩

end FurtherTheory
