/-
The invariants of the resolved conifold as integrals over the stable maps to the line.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldInvariant

/-!
# The Euler class of an obstruction bundle on the fixed loci of maps to a line

A torus acts on the line `ℙ¹` and on a vector bundle `N` over it.  On a fixed locus of the stable
maps `f` to the line, the integral of the Euler class of `R¹π_* f^*N - R⁰π_* f^*N` against the
virtual normal bundle for the maps *to the line* is the integral over the locus for the maps to the
total space of `N`.

For the resolved conifold `N` is `O(-1) ⊕ O(-1)`, whose pull backs have no sections.  So its
invariants `N_{g,d}` are the integrals of the Euler class of `R¹π_* f^*N` over the stable maps to
the line, evaluated by virtual localisation on the space of these maps.

## Main definitions

* `FurtherNotions.FixedLocus.eulerIntegral`: the integral over a fixed locus of the maps to a line.
* `StatementNotions.GromovWitten.obstructionIntegral`: the integral over all stable maps to the line.

## Main results

* `FurtherNotions.FixedLocus.integral_eq_eulerIntegral`: the maps to the total space of `N`.
* `FurtherNotions.FixedLocus.eulerIntegral_zero`: the virtual normal bundle for the maps to the line.
* `StatementNotions.GromovWitten.conifoldInvariant_eq_obstructionIntegral`: the resolved conifold.
-/

noncomputable section

open Finset FurtherTheory GromovWitten StableNodalCurve StableMappingClass.Moduli
open StableMappingClass.Recon

namespace FurtherNotions

/-- The contribution of a cover is that of one direction times that of the other ones. -/
theorem coverClass_succAbove {K : Type*} [Field K] {r : ℕ} (t : K) (a : Fin (r + 1) → K)
    (l : Fin (r + 1) → ℤ) (d : ℕ) (p : Fin (r + 1)) :
    coverClass t a l d = coverClass t ![a p] ![l p] d *
      coverClass t (fun i => a (p.succAbove i)) (fun i => l (p.succAbove i)) d := by
  simp only [coverClass, Fin.prod_univ_succAbove _ p, Fin.prod_univ_one]
  rfl

/-- Line bundles of one degree may be counted in any order. -/
theorem coverClass_perm {K : Type*} [Field K] {r : ℕ} (t : K) (a : Fin r → K) (l : ℤ) (d : ℕ)
    (σ : Equiv.Perm (Fin r)) :
    coverClass t (fun i => a (σ i)) (fun _ => l) d = coverClass t a (fun _ => l) d :=
  Equiv.prod_comp σ fun i => LinearMap.det (EdgeWeights.obstructionAction (t / d) (a i) (l * d)) /
    EdgeWeights.movingDet (EdgeWeights.globalAction (t / d) (a i) (l * d))

namespace FixedLocus

/-- The part of a vertex in `H¹(f^*T) - H⁰(f^*T)` is that of one direction times that of the other
ones. -/
theorem mapClass_succAbove {r : ℕ} (g : ℕ) (w : Fin (r + 1) → ℂ) (z : List ℂ) (a : List ℕ)
    (p : Fin (r + 1)) :
    mapClass g w z a = mapClass g ![w p] z a * mapClass g (fun i => w (p.succAbove i)) z a := by
  simp only [mapClass, Fin.prod_univ_succAbove _ p, Fin.prod_univ_one, mul_zpow, map_mul]
  exact mul_mul_mul_comm ..

/-- The directions at a vertex may be counted in any order. -/
theorem mapClass_perm {r : ℕ} (g : ℕ) (w : Fin r → ℂ) (z : List ℂ) (a : List ℕ)
    (σ : Equiv.Perm (Fin r)) : mapClass g (fun i => w (σ i)) z a = mapClass g w z a := by
  rw [mapClass, mapClass, Equiv.prod_comp σ w,
    Equiv.prod_comp σ fun i => dualHodgeClass g (numPoints g z.length a.length) (w i)]

/-- The **integral over a fixed locus of the maps to a line** of the Euler class of `H¹(f^*N) -
H⁰(f^*N)` against the virtual normal bundle for the maps to the line.  The bundle `N` is a sum of
line bundles of the degree `m`.  At the vertices the torus has the weights `t` on the tangent line
and `u` on the fibre of `N`. -/
def eulerIntegral {V E r : ℕ} (g : Fin V → ℕ) (t : Fin V → ℂ) (m : ℤ) (u : Fin V → Fin r → ℂ)
    (ends : Fin E → Bool → Fin V) (d : Fin E → ℕ) : ℂ :=
  let z := branches (fun i => ![t i]) (fun e b => (ends e b, 0)) d fun _ => []
  (∏ e, coverClass (t (ends e false)) ![t (ends e false)] ![2] (d e) *
      coverClass (t (ends e false)) (u (ends e false)) (fun _ => m) (d e)) *
    DeligneMumford.productIntegral g (fun i => numPoints (g i) (z i).length 0)
      (∏ i, evenPullback ⟨fun y => y i, continuous_apply i⟩
        (vertexClass (g i) ![t i] (z i) [] * mapClass (g i) (u i) (z i) []) :
        evenRing (∀ i, Moduli (g i) (numPoints (g i) (z i).length 0))).1 / ∏ e, (d e : ℂ)

/-- **The maps to the total space of `N`** have this integral over the locus. -/
theorem integral_eq_eulerIntegral {V E r : ℕ} (g : Fin V → ℕ) (w : Fin V → Fin (r + 1) → ℂ)
    {ends : Fin E → Bool → Fin V × Fin (r + 1)} {l : Fin E → Fin (r + 1) → ℤ} (d : Fin E → ℕ)
    {p : Fin (r + 1)} {m : ℤ} (hp : ∀ e b, (ends e b).2 = p) (hl : ∀ e, l e p = 2)
    (hm : ∀ e i, l e (p.succAbove i) = m) (u : Fin V → Fin r → ℂ)
    (hu : ∀ i, ∃ σ : Equiv.Perm (Fin r), ∀ j, w i (p.succAbove j) = u i (σ j)) :
    integral g w ends l d (fun _ => []) =
      eulerIntegral g (fun i => w i p) m u (fun e b => (ends e b).1) d := by
  have hz : branches w ends d (fun _ => []) =
      branches (fun i => ![w i p]) (fun e b => ((ends e b).1, 0)) d fun _ => [] := by
    funext i
    simp [branches, hp]
  choose σ hσ using hu
  have hc (e : Fin E) :
      coverClass (w (ends e false).1 (ends e false).2) (w (ends e false).1) (l e) (d e) =
        coverClass (w (ends e false).1 p) ![w (ends e false).1 p] ![2] (d e) *
          coverClass (w (ends e false).1 p) (u (ends e false).1) (fun _ => m) (d e) := by
    rw [hp, coverClass_succAbove _ _ _ _ p, hl, ← coverClass_perm _ (u _) _ _ (σ (ends e false).1)]
    simp only [hσ, hm]
  have hv (i : Fin V) (z : List ℂ) : vertexClass (g i) (w i) z [] =
      vertexClass (g i) ![w i p] z [] * mapClass (g i) (u i) z [] := by
    rw [vertexClass, vertexClass, mapClass_succAbove _ _ _ _ p, ← mapClass_perm _ (u i) _ _ (σ i)]
    simp only [hσ]
    ring
  let F (z : Fin V → List ℂ) : ℂ :=
    (∏ e, coverClass (w (ends e false).1 (ends e false).2) (w (ends e false).1) (l e) (d e)) *
      DeligneMumford.productIntegral g (fun i => numPoints (g i) (z i).length 0)
        (∏ i, evenPullback ⟨fun y => y i, continuous_apply i⟩ (vertexClass (g i) (w i) (z i) []) :
          evenRing (∀ i, Moduli (g i) (numPoints (g i) (z i).length 0))).1 / ∏ e, (d e : ℂ)
  refine (congrArg F hz).trans ?_
  simp only [F, hc, hv]
  rfl

/-- Without a bundle this is the integral over the fixed locus for the maps to the line. -/
theorem eulerIntegral_zero {V E : ℕ} (g : Fin V → ℕ) (t : Fin V → ℂ) (m : ℤ)
    (ends : Fin E → Bool → Fin V) (d : Fin E → ℕ) :
    eulerIntegral g t m (fun _ => ![]) ends d =
      integral g (fun i => ![t i]) (fun e b => (ends e b, 0)) (fun _ => ![2]) d fun _ => [] := by
  have h := integral_eq_eulerIntegral g (fun i => ![t i]) (ends := fun e b => (ends e b, 0))
    (l := fun _ => ![2]) d (p := 0) (m := m) (fun _ _ => rfl) (fun _ => rfl) (fun _ i => i.elim0)
    (fun _ => ![]) fun _ => ⟨1, fun i => i.elim0⟩
  exact h.symm

end FixedLocus

end FurtherNotions

namespace StatementNotions.GromovWitten

open FurtherNotions FixedLocus

/-- The **integral over the stable maps to the line** of the Euler class of `R¹π_* f^* (O(-1) ⊕
O(-1))`, in genus `g` and degree `d`, by virtual localisation: a sum over the loci of the maps that
a torus fixes, against their virtual normal bundles in the space of the maps to the line.  At the
first fixed point the torus has the weight `t` on the tangent line, and `a` and `b` on the fibres of
the two summands. -/
def obstructionIntegral (t : ℂ) (g d : ℕ) (a b : ℂ) : ℂ :=
  ∑ᶠ Γ : {Γ : resolvedConifold.LocalizationGraph //
      Γ.totalGenus = g ∧ Γ.curveClass = conifoldClass d},
    eulerIntegral Γ.1.genus (fun v => if (Γ.1.place v).val = 0 then t else -t) (-1)
      (fun v => if (Γ.1.place v).val = 0 then ![a, b] else ![a + t, b + t]) Γ.1.endVertex
      Γ.1.degree / (Γ.1.numVertices.factorial * Γ.1.numEdges.factorial * 2 ^ Γ.1.numEdges : ℕ)

/-- **The equivariant invariants of the resolved conifold are integrals over the stable maps to the
line.** -/
theorem virtualIntegral_eq_obstructionIntegral {t : ℂ} (ht : t ≠ 0) (g : ℕ) {d : ℕ} (hd : 0 < d)
    (a b : ℂ) : virtualIntegral t g d a b = obstructionIntegral t g d a b := by
  have hn : ∀ e : resolvedConifold.InteriorSide, e.normalDegree = (-1, -1) := fun e => by
    rcases GopakumarVafa.interiorSide_eq_or e with rfl | rfl <;> decide
  rw [virtualIntegral_eq_fixedIntegral ht, ToricTriangulation.fixedIntegral,
    if_neg (GopakumarVafa.conifoldClass_ne_zero hd.ne'), torusWeight_resolvedConifold]
  refine finsum_congr fun Γ => ?_
  rw [Fintype.sum_unique, univ_eq_empty, prod_empty, one_mul,
    ToricTriangulation.LocalizationGraph.fixedIntegral]
  refine congrArg (· / _) ((integral_eq_eulerIntegral Γ.1.genus _ Γ.1.degree (p := 1) (m := -1)
    (endAxis_resolvedConifold Γ.1) (fun e => ?_) (fun e i => ?_)
    (fun v => if (Γ.1.place v).val = 0 then ![a, b] else ![a + t, b + t]) fun v => ?_).trans ?_)
  · simp [endAxis_resolvedConifold]
  · simp only [endAxis_resolvedConifold, hn]
    fin_cases i <;> rfl
  · split_ifs
    · exact ⟨Equiv.swap 0 1, fun j => by fin_cases j <;> rfl⟩
    · exact ⟨1, fun j => by fin_cases j <;> rfl⟩
  · congr 1
    funext v
    split_ifs <;> rfl

/-- **The invariant `N_{g,d}` of the resolved conifold is the integral of the Euler class of the
obstruction bundle** `R¹π_* f^* (O(-1) ⊕ O(-1))` over the stable maps to the line. -/
theorem conifoldInvariant_eq_obstructionIntegral (g : ℕ) {d : ℕ} (hd : 0 < d) :
    (conifoldInvariant g d : ℂ) = obstructionIntegral 1 g d 0 (-1) := by
  rw [ratCast_conifoldInvariant_eq_virtualIntegral,
    virtualIntegral_eq_obstructionIntegral one_ne_zero g hd]

end StatementNotions.GromovWitten
