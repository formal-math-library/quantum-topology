/-
Lemmas only: the signed configurations over a class of index one of any multiplicity.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedEnds
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity

/-!
# Signed configurations over any class of index one

At regular paths and a regular family every configuration of a disc of index one and a rigid
triangle is glued with its sign, whatever its multiplicities at the basepoints.  So when the
triangles of a class of index one have bounded charts, the signs of the configurations over the
class add up to zero (Ozsváth and Szabó, proof of Theorem 8.12, with signs).

## Main definitions

* `FloerTheory.TriangleLevels.signOf`: the sign of a configuration.

## Main results

* `FloerTheory.TriangleLevels.finsum_signOf_eq_zero`: the signed ends over a class.
-/

open Set Metric Filter HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.TriangleLevels

open FarFloer.Signs

section Sign

variable {n : ℕ} {D : MultiDiagram n} {i j l : Fin n}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))

/-- The sign of a configuration of a disc of index one and a rigid triangle of any classes. -/
def signOf {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} :
    MinusTriangle.Configurations (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Jab Jbc Jac K x y v → ℤ :=
  configurationSign
    (DA := fun x x' : D.Generator i j => MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ D.curve i) (range ∘ D.curve j) Jab x.1 x'.1)
    (DB := fun y y' : D.Generator j l => MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ D.curve j) (range ∘ D.curve l) Jbc y.1 y'.1)
    (DC := fun v v' : D.Generator i l => MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ D.curve i) (range ∘ D.curve l) Jac v.1 v'.1)
    (N := fun (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) =>
      MinusTriangle.RigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) K
        x.1 y.1 v.1)
    (fun x x' O => oab.diskSign (x := x) (y := x') Jab O.1.1 O.2.1)
    (fun y y' O => obc.diskSign (x := y) (y := y') Jbc O.1.1 O.2.1)
    (fun v v' O => oac.diskSign (x := v) (y := v') Jac O.1.1 O.2.1)
    (fun x y v A => o.triangleSign (x := x) (y := y) (v := v) K A.1.1 A.2.1)
    (fun x => (-1) ^ (o.degree x).val) x y v

end Sign

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)

omit hij hjl hil hJij hJjl hJil hK in
/-- An orbit of index one at a regular path has a sign. -/
theorem isUnit_diskSign_of_isRegularPath {a b : Fin N} (hab : a ≠ b) {P : D.PathOn}
    (hP : Δ.IsRegularPath p a b hab P) (hp : 2 < p) (hp' : p ≠ ⊤)
    (os : CoherentOrientation {Q | (Δ.pairData a b hab).IsPath Q}
      (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)))
    {x y : D.Generator a b}
    (O : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.curve a)
      (range ∘ D.curve b) P x.1 y.1) : IsUnit (os.diskSign (x := x) (y := y) P O.1.1 O.2.1) :=
  Int.isUnit_iff.2 (diskSign_eq_one_or_of_isRegularDisc (Δ.pairData a b hab) hp hp' (fun _ h => h)
    os hP.path O.1.2 (fun u hu => hP.regular hP.path x y u
      (TR.mem_moduliSpace_iff_isDisc (A := Δ.pairData a b hab) (J := ⟨P, hP.path⟩)
        |>.1 hu).1
      (GLUA.exists_ne_of_isMaslovIndex (D.isCurveFamily_curve a) (D.isCurveFamily_curve b)
        (D.transverse a b hab) x.2 O.1.2 one_ne_zero hu.2.1 hu.2.2.1)) O.2.2)

include hij hjl hil hp hp' hJij hJjl hJil hK

/-- **The configurations have signs.** -/
theorem signOf_eq_one_or
    {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
    {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {G : Set (D.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
    (hK𝒦 : K ∈ 𝒦) {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (t : MinusTriangle.Configurations (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) K x y v) : signOf o K t = 1 ∨ signOf o K t = -1 := by
  have hA : ∀ {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      (A : MinusTriangle.RigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        K x.1 y.1 v.1), IsUnit (o.triangleSign (x := x) (y := y) (v := v) K A.1.1 A.2.1) :=
    fun {x y v} A => Int.isUnit_iff.2 (triangleSign_eq_one_or o
      (exists_hasTriangleSign_of_isRegularFamily Δ hij hjl hil hp hp' hJij hJjl hJil hK o hK𝒦
        A.1.2 A.2.2))
  refine Int.isUnit_iff.1 ?_
  rcases t with ((⟨q, O, A⟩ | ⟨q, O, A⟩) | ⟨q, A, O⟩) <;> simp only [signOf, configurationSign]
  · exact (isUnit_diskSign_of_isRegularPath Δ hij hJij hp hp' oab O).mul (hA A)
  · exact (isUnit_one.neg.pow _).mul
      ((isUnit_diskSign_of_isRegularPath Δ hjl hJjl hp hp' obc O).mul (hA A))
  · exact ((hA A).mul (isUnit_diskSign_of_isRegularPath Δ hil hJil hp hp' oac O)).neg

set_option maxHeartbeats 1600000 in
/-- **The signed ends over a class.**  When the triangles of a class of index one have bounded
charts and the configurations over it are finitely many, their signs add up to zero. -/
theorem finsum_signOf_eq_zero
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
    {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {G : Set (D.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
    (hK𝒦 : K ∈ 𝒦)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
    (hk : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 1)
    [Finite {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) K x y v t = k}]
    (hcharts : ∀ u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      (∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k) → ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1) lowerDomain
          T' A' (fun _ => K) K (J i j) u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
          cornerDomain T' A' (fun _ => K) K (J j l) u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1 upperDomain
          T' A' (fun _ => K) K (J i l) u) :
    ∑ᶠ t : {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) K x y v t = k}, signOf o K t.1 = 0 := by
  classical
  have hfred := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hab := D.transverse i j hij
  have hbc := D.transverse j l hjl
  have hac := D.transverse i l hil
  have hnd := fun q => D.notMem_torus_of_mem (p := q) hij hjl hil
  -- one disc of each orbit
  choose r₁ hr₁ hr₁' using fun (q q' : D.Generator i j) (o : MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve j) (J i j) q.1 q'.1) => o.2.2
  choose r₂ hr₂ hr₂' using fun (q q' : D.Generator j l) (o : MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk (range ∘ D.curve j) (range ∘ D.curve l) (J j l) q.1 q'.1) => o.2.2
  choose r₃ hr₃ hr₃' using fun (q q' : D.Generator i l) (o : MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve l) (J i l) q.1 q'.1) => o.2.2
  let vert : MinusTriangle.Configurations (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (J i j) (J j l) (J i l) K x y v → Fin 3 :=
    Sum.elim (Sum.elim (fun _ => 2) fun _ => 1) fun _ => 0
  let pt : MinusTriangle.Configurations (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (J i j) (J j l) (J i l) K x y v →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    Sum.elim (Sum.elim (fun t => t.2.2.2.1) fun t => t.2.2.2.1) fun t => t.2.1.2.1
  let dsc : MinusTriangle.Configurations (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (J i j) (J j l) (J i l) K x y v →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    Sum.elim (Sum.elim (fun t => Duality.halfTurn (r₁ x t.1 t.2.1))
      fun t => Duality.halfTurn (r₂ y t.1 t.2.1)) fun t => r₃ t.1 v t.2.2
  have hne : ∀ {z z' : closedBall (0 : ℂ) 1}
      {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}, w z ≠ w z' →
      Duality.halfTurn w (Duality.negDisk z) ≠ Duality.halfTurn w (Duality.negDisk z') :=
    fun {z z' w} h e => h ((congrArg w (Subtype.ext (neg_neg (z : ℂ)).symm)).trans
      (e.trans (congrArg w (Subtype.ext (neg_neg (z' : ℂ))))))
  have hspec : ∀ t, pt t (vertexPoint (vert t - 1)) = ![v.1, y.1, x.1] (vert t - 1) ∧
      pt t (vertexPoint (vert t - 1)) ≠ pt t (vertexPoint (vert t)) ∧
      dsc t (vertexPoint 2) = pt t (vertexPoint (vert t)) ∧
      dsc t (vertexPoint 0) = ![v.1, y.1, x.1] (vert t) ∧
      ∃ c c', dsc t c ≠ dsc t c' := by
    rintro ((⟨q, o, ψ, a, hA⟩ | ⟨q, o, ψ, a, hA⟩) | ⟨q, ⟨ψ, a, hA⟩, o⟩) <;>
      obtain ⟨hU, -⟩ := id hA
    · obtain ⟨-, hD, hq, -⟩ := hr₁ x q o
      obtain ⟨c, c', hc'⟩ := GLUA.exists_ne_of_isMaslovIndex ha hb hab x.2
        (show IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) o.1.1 1 from o.1.2)
        one_ne_zero hD hq
      exact ⟨hU.apply_vertexPoint _, hU.apply_vertexPoint_ne hnd _,
        ((Duality.isWhitneyDisk_halfTurn hD).1 _ rfl).trans (hU.apply_vertexPoint 2).symm,
        (Duality.isWhitneyDisk_halfTurn hD).2.1 _ rfl, _, _, hne hc'⟩
    · obtain ⟨-, hD, hq, -⟩ := hr₂ y q o
      obtain ⟨c, c', hc'⟩ := GLUA.exists_ne_of_isMaslovIndex hb hc hbc y.2
        (show IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) o.1.1 1 from o.1.2)
        one_ne_zero hD hq
      exact ⟨hU.apply_vertexPoint _, hU.apply_vertexPoint_ne hnd _,
        ((Duality.isWhitneyDisk_halfTurn hD).1 _ rfl).trans (hU.apply_vertexPoint 1).symm,
        (Duality.isWhitneyDisk_halfTurn hD).2.1 _ rfl, _, _, hne hc'⟩
    · obtain ⟨-, hD, hq, -⟩ := hr₃ q v o
      exact ⟨hU.apply_vertexPoint _, hU.apply_vertexPoint_ne hnd _,
        (hD.1 _ rfl).trans (hU.apply_vertexPoint 0).symm, hD.2.1 _ rfl,
        GLUA.exists_ne_of_isMaslovIndex ha hc hac q.2
          (show IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) o.1.1 1 from o.1.2)
          one_ne_zero hD hq⟩
  have hneU : ∀ t, ∃ s r, pt t (vertexReading (vert t) s r) ≠ pt t (vertexPoint (vert t - 1)) := by
    intro t
    obtain ⟨R, hR⟩ := (hasLimits_vertexReading (pt t) (vert t)).atTop _
      (dist_pos.2 (hspec t).2.1)
    exact ⟨0, R, fun h => lt_irrefl _ (h ▸ hR 0 R le_rfl)⟩
  have hneD : ∀ t, ∃ s r, dsc t (GLUB.stripPointIn s r) ≠ dsc t (vertexPoint 0) := fun t =>
    GLUB.exists_stripCurve_ne (e := id) Function.injective_id (hspec t).2.2.2.2 _
  have hglue : ∀ t : {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) (J i j) (J j l) (J i l) K x y v t = k},
      IsGluedWithSign (Subtype.val : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k →
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (vert t.1) (pt t.1) (dsc t.1) (positiveTriangleCoordinates o p K k Subtype.val)
        (signOf o K t.1) := by
    rintro ⟨t, ht⟩
    have hU := hneU t
    have hD := hneD t
    have hnode := (hspec t).2.2.1
    subst ht
    rcases t with ((⟨q, O, ⟨c, hc0⟩, a⟩ | ⟨q, O, ⟨c, hc0⟩, a⟩) | ⟨q, ⟨⟨c, hc0⟩, a⟩, O⟩)
    · exact isGluedWithSign_first Δ hij hjl hil hp hp' hJij hJjl hJil hK he o hK𝒦 hc0 a.2 O.1.2
        (hr₁ x q O) O.2.2 (hr₁' x q O ▸ IsTranslate.refl _) hk ⟨hnode, hU, hD⟩
    · exact isGluedWithSign_middle Δ hij hjl hil hp hp' hJij hJjl hJil hK he o hK𝒦 hc0 a.2 O.1.2
        (hr₂ y q O) O.2.2 (hr₂' y q O ▸ IsTranslate.refl _) hk ⟨hU, hD⟩
    · exact isGluedWithSign_top Δ hij hjl hil hp hp' hJij hJjl hJil hK he o hK𝒦 hc0 a.2 O.1.2
        (hr₃ q v O) O.2.2 (hr₃' q v O ▸ IsTranslate.refl _) hk ⟨hU, hD⟩
  choose Φ hΦ hex huniq hdir using hglue
  refine sum_sign_eq_zero_of_configurations (A := triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k)
    (ev := Subtype.val) (fun a => ?_) continuous_subtype_val
    (k := fun t => vert t.1) (U := fun t => pt t.1) (D := fun t => dsc t.1) (fun t => hneU t.1)
    (fun t a => ?_) (fun t => (hspec t.1).2.2.1) (fun t a => ?_)
    (fun t => (hspec t.1).2.2.2.2) (fun t t' hk' hU' _ hτ => ?_) hΦ hex huniq (fun w => ?_)
    (isOrientingFamily_triangleModuli Δ hij hjl hil hp hp' hJij.path hJjl.path hJil.path hfam he
      o hK𝒦 hreg k hk)
    (fun t => signOf_eq_one_or Δ hij hjl hil hp hp' hJij hJjl hJil hK o hK𝒦 t.1) hdir
  · obtain ⟨c, hc⟩ := Δ.exists_chart_regularTriangle (J := ⟨K, hfam⟩) (n := 1) hij hjl hil
      hJij.path hJjl.path hJil.path he hp hp' (Δ.hasTriangleCoefficients hij hjl _ _ _ T)
      (hfred T hT) (hindex T hT) hreg (by exact_mod_cast hk) a
    exact ⟨c.trans ((PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).trans
      (Homeomorph.funUnique (Fin 1) ℝ)).toOpenPartialHomeomorph, by simpa using hc⟩
  · rw [(hspec t.1).1, (a.2.fst).apply_vertexPoint]
  · rw [(hspec t.1).2.2.2.1, (a.2.fst).apply_vertexPoint]
  · obtain ⟨τ, hτ⟩ := hτ
    have hF := GLUB.isTranslate_of_stripCurve_eq (e := id) Function.injective_id hτ
    refine Subtype.ext ?_
    revert hk' hU' hF
    rcases t.1 with ((⟨q, o, ⟨c, hc0⟩, a⟩ | ⟨q, o, ⟨c, hc0⟩, a⟩) | ⟨q, ⟨⟨c, hc0⟩, a⟩, o⟩) <;>
      rcases t'.1 with ((⟨q', o', ⟨c', hc0'⟩, a'⟩ | ⟨q', o', ⟨c', hc0'⟩, a'⟩) |
        ⟨q', ⟨⟨c', hc0'⟩, a'⟩, o'⟩) <;>
      simp only [vert, pt, dsc, Sum.elim_inl, Sum.elim_inr, Fin.reduceEq, false_implies,
        true_implies] <;>
      intro hU' hF
    · obtain rfl : q = q' := Subtype.ext (((a.2.fst.apply_vertexPoint 2).symm.trans
        (DFunLike.congr_fun hU' _)).trans (a'.2.fst.apply_vertexPoint 2))
      have hF' := Duality.isTranslate_halfTurn hF
      rw [Duality.halfTurn_halfTurn, Duality.halfTurn_halfTurn] at hF'
      obtain rfl := MinusDifferential.indexOneDiscs_eq_of_isTranslate
        ⟨hr₁ x q o, hr₁' x q o⟩ ⟨hr₁ x q o', hr₁' x q o'⟩ hF'
      obtain ⟨u, hu⟩ := a
      obtain ⟨u', hu'⟩ := a'
      obtain rfl : u = u' := hU'
      obtain rfl : c = c' := hu.snd.1.symm.trans hu'.snd.1
      rfl
    · obtain rfl : q = q' := Subtype.ext (((a.2.fst.apply_vertexPoint 1).symm.trans
        (DFunLike.congr_fun hU' _)).trans (a'.2.fst.apply_vertexPoint 1))
      have hF' := Duality.isTranslate_halfTurn hF
      rw [Duality.halfTurn_halfTurn, Duality.halfTurn_halfTurn] at hF'
      obtain rfl := MinusDifferential.indexOneDiscs_eq_of_isTranslate
        ⟨hr₂ y q o, hr₂' y q o⟩ ⟨hr₂ y q o', hr₂' y q o'⟩ hF'
      obtain ⟨u, hu⟩ := a
      obtain ⟨u', hu'⟩ := a'
      obtain rfl : u = u' := hU'
      obtain rfl : c = c' := hu.snd.1.symm.trans hu'.snd.1
      rfl
    · obtain rfl : q = q' := Subtype.ext (((a.2.fst.apply_vertexPoint 0).symm.trans
        (DFunLike.congr_fun hU' _)).trans (a'.2.fst.apply_vertexPoint 0))
      obtain rfl := MinusDifferential.indexOneDiscs_eq_of_isTranslate
        ⟨hr₃ q v o, hr₃' q v o⟩ ⟨hr₃ q v o', hr₃' q v o'⟩ hF
      obtain ⟨u, hu⟩ := a
      obtain ⟨u', hu'⟩ := a'
      obtain rfl : u = u' := hU'
      obtain rfl : c = c' := hu.snd.1.symm.trans hu'.snd.1
      rfl
  -- a sequence without limit breaks once
  obtain ⟨T', A', h₁, h₂, h₃⟩ := hcharts (fun m => (w m).1) fun m => (w m).2
  have hpab := hJij.hasPositiveIndex hp hp'
  have hpbc := hJjl.hasPositiveIndex hp hp'
  have hpac := hJil.hasPositiveIndex hp hp'
  have huniq : ∀ {q : D.Generator i j} {q' : D.Generator j l} {m : D.Generator i l}
      (c : D.TriClass q q' m), ∃! μ,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ :=
    fun c => Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac c
  have hzero : ∀ {q : D.Generator i j} {q' : D.Generator j l} {m : D.Generator i l}
      (c : D.TriClass q q' m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c).Nonempty →
      D.IndexAtLeast c 0 := fun c h => by
    obtain ⟨μ, hμ, -⟩ := huniq c
    exact ⟨μ, hμ, Δ.index_nonneg_of_mem_regular hij hjl hil hindex hK hJij hJjl hJil h hμ⟩
  obtain ⟨φ, hφ, halt⟩ := D.exists_subseq_tendsto_or_breaking_once hij hjl hil
    (fun m => (w m).2)
    (fun z hz => (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩)
    hJij.path.1 hJjl.path.1 hJil.path.1 he h₁ h₂ h₃
    (fun b _ _ _ c => D.IndexAtLeast c (b : ℤ))
    (fun _ _ _ c h => Nat.cast_zero (R := ℤ) ▸ hzero c h)
    (fun b _ _ _ _ _ _ hd h => Nat.cast_succ (R := ℤ) b ▸ h.spliceFirst hij hjl hil hpab hd)
    (fun b _ _ _ _ _ _ hd h => Nat.cast_succ (R := ℤ) b ▸ h.spliceSecond hij hjl hil hpbc hd)
    (fun b _ _ _ _ _ _ hd h => Nat.cast_succ (R := ℤ) b ▸ h.spliceThird hij hjl hil hpac hd)
    (fun b hb' => by
      obtain ⟨ν, hν, hle⟩ := hb'
      obtain rfl : ν = 1 := (huniq k).unique hν hk
      exact_mod_cast hle)
  rcases halt with ⟨U, hU, hlim⟩ | ⟨q, d, c, w', hw', U, hU, ⟨z, hz⟩, hsp, hnear⟩ |
    ⟨q, d, c, w', hw', U, hU, ⟨z, hz⟩, hsp, hnear⟩ | ⟨q, d, c, w', hw', U, hU, ⟨z, hz⟩, hsp, hnear⟩
  · exact Or.inl ⟨⟨U, hU⟩, φ, hφ, tendsto_subtype_rng.2 hlim⟩
  · obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab d
    obtain ⟨ν, hν, hν0⟩ := hzero c ⟨U, hU⟩
    have hρ1 := hpab _ _ d w' hw' (exists_apply_ne_apply (Or.inr hw'.2.choose.2.1) ⟨z, hz⟩) ρ hρ
    have hsum : ρ + ν = 1 := (huniq k).unique
      (hsp ▸ Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hρ hν) hk
    obtain rfl : ν = 0 := by omega
    obtain rfl : ρ = 1 := by omega
    let o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.curve i)
        (range ∘ D.curve j) (J i j) x.1 q.1 :=
      ⟨⟨d, hρ⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    refine Or.inr ⟨⟨.inl (.inl ⟨q, o, ⟨⟨c, hν⟩, ⟨U, hU⟩⟩⟩), hsp⟩, φ, hφ, fun ε hε => ?_⟩
    exact eventually_isNearVertex_of_isTranslate (Duality.isTranslate_halfTurn
      (show r₁ x q o ∈ {w'' | IsTranslate w' w''} from
        show r₁ x q o ∈ (o.2 : Set _) from by rw [hr₁' x q o]; exact IsTranslate.refl _)) hnear hε
  · obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc hbc d
    obtain ⟨ν, hν, hν0⟩ := hzero c ⟨U, hU⟩
    have hρ1 := hpbc _ _ d w' hw' (exists_apply_ne_apply (Or.inr hw'.2.choose.2.1) ⟨z, hz⟩) ρ hρ
    have hsum : ρ + ν = 1 := (huniq k).unique
      (hsp ▸ Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hρ hν) hk
    obtain rfl : ν = 0 := by omega
    obtain rfl : ρ = 1 := by omega
    let o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.curve j)
        (range ∘ D.curve l) (J j l) y.1 q.1 :=
      ⟨⟨d, hρ⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    refine Or.inr ⟨⟨.inl (.inr ⟨q, o, ⟨⟨c, hν⟩, ⟨U, hU⟩⟩⟩), hsp⟩, φ, hφ, fun ε hε => ?_⟩
    exact eventually_isNearVertex_of_isTranslate (Duality.isTranslate_halfTurn
      (show r₂ y q o ∈ {w'' | IsTranslate w' w''} from
        show r₂ y q o ∈ (o.2 : Set _) from by rw [hr₂' y q o]; exact IsTranslate.refl _)) hnear hε
  · obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hc hac d
    obtain ⟨ν, hν, hν0⟩ := hzero c ⟨U, hU⟩
    have hρ1 := hpac _ _ d w' hw' (exists_apply_ne_apply (Or.inl hw'.2.choose.1) ⟨z, hz⟩) ρ hρ
    have hsum : ν + ρ = 1 := (huniq k).unique
      (hsp ▸ Polygon.isTriangleIndex_spliceThird ha hb hc hab hbc hac hν hρ) hk
    obtain rfl : ν = 0 := by omega
    obtain rfl : ρ = 1 := by omega
    let o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.curve i)
        (range ∘ D.curve l) (J i l) q.1 v.1 :=
      ⟨⟨d, hρ⟩, ⟨{w'' | IsTranslate w' w''}, w', hw', rfl⟩⟩
    refine Or.inr ⟨⟨.inr ⟨q, ⟨⟨c, hν⟩, ⟨U, hU⟩⟩, o⟩, hsp⟩, φ, hφ, fun ε hε => ?_⟩
    exact eventually_isNearVertex_of_isTranslate
      (show r₃ q v o ∈ {w'' | IsTranslate w' w''} from
        show r₃ q v o ∈ (o.2 : Set _) from by rw [hr₃' q v o]; exact IsTranslate.refl _) hnear hε

end FloerTheory.TriangleLevels

end
