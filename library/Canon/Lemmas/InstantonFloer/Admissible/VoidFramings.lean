/-
Framings over the cylinder of the manifold with no points.
-/
import Mathlib.Tactic
import Canon.Lemmas.InstantonFloer.Admissible.SobolevFramings
import Canon.Lemmas.InstantonFloer.Admissible.ZeroSpace
import Canon.Lemmas.InstantonFloer.ComplexFraming
import Canon.Lemmas.InstantonFloer.Webs.EmptyModel

/-!
# Framings over the manifold with no points

Over the cylinder of a space with no points all sections agree, the border without unknowns and
equations frames every operator, and borders are carried into each other with the product of their
signs relative to it.  Complex framings have the sign one, and the index along any path is zero.

## Main results

* `InstantonFloer.Admissible.VoidCylinder.isFraming_voidBorder`: the empty border is a framing.
* `InstantonFloer.Admissible.VoidCylinder.isTransportSign_void_iff`: the signs of the transport.
-/

noncomputable section

namespace InstantonFloer.Admissible.VoidCylinder

open scoped Manifold ContDiff Topology
open Set Filter Module InstantonWeb
open InstantonWeb.EmptyModel (NoPoints baseAtlas baseMetric)
open SingularInstanton (Border TransportSign)

variable {P : BifoldBundle baseAtlas}
  {D E E' F F' J : (ℝ → FramePair baseAtlas) → ℝ → FramePair baseAtlas}
  {b b' c c' : Border (ℝ → FramePair baseAtlas) (ℝ → FramePair baseAtlas)}

/-- Paths of pairs on a bifold with no chart agree. -/
theorem path_eq (u v : ℝ → FramePair baseAtlas) : u = v :=
  funext fun _ => InstantonWeb.EmptyModel.pair_eq _ _

/-- The index along any path on the bifold with no points is zero. -/
theorem hasIndex_void_iff (L : SpinLift P ((univ : Set NoPoints) \ (∅ ∪ ∅)))
    (B : ℝ → FrameOneForm baseAtlas) (d : ℤ) :
    HasIndex baseMetric ([] : Perturbation baseAtlas univ ∅) L B d ↔ d = 0 := by
  constructor
  · rintro ⟨k, m, v, z, hd, hv, -, -, hz, hu⟩
    have hk : k = 0 := by
      by_contra h
      exact hv.ne_zero (⟨0, Nat.pos_of_ne_zero h⟩ : Fin k) (path_eq _ _)
    have hm : m = 0 := by
      by_contra h
      obtain ⟨c₀, -, huniq⟩ := hu (z ⟨0, Nat.pos_of_ne_zero h⟩) (hz _)
      have any : ∀ c₁ : Fin m → ℝ, c₁ = c₀ := fun c₁ => huniq c₁
        ⟨z ⟨0, Nat.pos_of_ne_zero h⟩, hz _, fun _ i => i.elim⟩
      have := congrFun ((any 1).trans (any 0).symm) ⟨0, Nat.pos_of_ne_zero h⟩
      simp at this
    omega
  · rintro rfl
    refine ⟨0, 0, Fin.elim0, Fin.elim0, by simp, linearIndependent_empty_type, fun j => j.elim0,
      fun u _ _ => by rw [path_eq u 0]; exact zero_mem _, fun j => j.elim0, fun y hy => ?_⟩
    exact ⟨Fin.elim0, ⟨y, hy, fun _ i => i.elim⟩, fun c _ => funext fun j => j.elim0⟩

/-- The border without unknowns and equations. -/
def voidBorder : Border (ℝ → FramePair baseAtlas) (ℝ → FramePair baseAtlas) :=
  ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

/-- Classes of paths of pairs agree. -/
instance : Subsingleton (SectionClass baseAtlas) :=
  ⟨fun u v => by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [path_eq u v]⟩

/-- All classes lie in the weighted Sobolev spaces. -/
theorem sobolevSpace_void (P : BifoldBundle baseAtlas) (ε : ℝ) (k : ℕ) :
    sobolevSpace P ε k = ((⊤ : Submodule ℝ (SectionClass baseAtlas)) : Set _) :=
  eq_univ_of_forall fun _ => ⟨0, fun _ => 0, Subsingleton.elim _ _,
    fun _ => ⟨fun _ => (GaugeAnalysis.pairForms P).zero_mem, nofun, 0, fun _ _ => rfl⟩, nofun,
      ⟨(∅, fun _ => ∅), nofun, fun p => (InstantonWeb.EmptyModel.no_point p).elim⟩,
        fun _ _ => tendsto_const_nhds.congr fun _ => (Finset.sum_eq_zero fun i _ => i.elim).symm⟩

variable (P D) in
/-- The border without unknowns and equations frames every operator. -/
theorem isFraming_voidBorder : IsFraming P D voidBorder := by
  refine ⟨⟨fun j => j.elim0, fun i => i.elim0⟩, .of_forall fun ε => ?_⟩
  rw [sobolevSpace_void, sobolevSpace_void]
  exact SingularInstanton.isFraming_iff_of_subsingleton.2 ⟨fun i => i.elim0,
    fun _ => funext fun i => i.elim0, isUnit_of_subsingleton (M := Matrix (Fin 0) (Fin 0) ℝ) _⟩

variable (P D) in
/-- All operators are linear on the weighted Sobolev spaces. -/
theorem isLinearOn_void : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    SingularInstanton.IsLinearOn (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0) :=
  .of_forall fun _ => ⟨⟨⊤, (sobolevSpace_void ..).symm, fun _ _ => Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _⟩, ⊤, (sobolevSpace_void ..).symm⟩

/-- There is one border without unknowns and equations. -/
theorem eq_of_level_zero {U T : Type*} (b c : Border U T) (hb : b.m = 0 ∧ b.n = 0)
    (hc : c.m = 0 ∧ c.n = 0) : b = c := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  obtain ⟨m', n', ψ', Q', N'⟩ := c
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := hb
  obtain ⟨rfl, rfl⟩ : m' = 0 ∧ n' = 0 := hc
  rw [show ψ = ψ' from funext fun j => j.elim0,
    show Q = Q' from funext fun _ => funext fun j => j.elim0,
    show N = N' from funext fun j => j.elim0]

variable (P D J) in
/-- The empty border is a complex framing of every operator. -/
theorem isComplexFraming_voidBorder : IsComplexFraming P D J voidBorder :=
  ⟨(isFraming_voidBorder P D).1, (isFraming_voidBorder P D).2.mono fun _ h =>
    ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0, eq_of_level_zero _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩,
      fun _ _ i => i.elim0, h⟩⟩

/-- A framing without added unknowns is the empty border. -/
theorem eq_voidBorder (hb : IsFraming P D b) (hm : b.m = 0) : b = voidBorder := by
  obtain ⟨ε, hb, he⟩ := (hb.2.and (isFraming_voidBorder P D).2).exists
  rw [sobolevSpace_void, sobolevSpace_void] at hb he
  have : b.n + 0 = 0 + b.m := hb.index_eq (U0 := ⊤) (T0 := ⊤)
    ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩ he
  exact eq_of_level_zero b voidBorder ⟨hm, by omega⟩ ⟨rfl, rfl⟩

/-- Carrying a border along changes nothing. -/
theorem transport_void (b : Border (ℝ → FramePair baseAtlas) (ℝ → FramePair baseAtlas))
    (f f' : (ℝ → FramePair baseAtlas) → ℝ → FramePair baseAtlas) : b.transport f f' = b := by
  obtain rfl : f = id := funext fun _ => path_eq _ _
  obtain rfl : f' = id := funext fun _ => path_eq _ _
  rfl

/-- Joining the empty border changes nothing. -/
theorem append_voidBorder (b : Border (ℝ → FramePair baseAtlas) (ℝ → FramePair baseAtlas)) :
    b.append voidBorder = b := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  have h1 : Fin.append ψ (Fin.elim0 : Fin 0 → ℝ → FramePair baseAtlas) = ψ :=
    (Fin.append_elim0 ψ).trans rfl
  have h2 : (fun u => Fin.append (Q u) (Fin.elim0 : Fin 0 → ℝ)) = Q :=
    funext fun u => (Fin.append_elim0 (Q u)).trans rfl
  have h3 : (Matrix.of fun (i : Fin (n + 0)) (j : Fin (m + 0)) =>
      Fin.addCases (fun i₁ => Fin.addCases (N i₁) (0 : Fin 0 → ℝ) j)
        (fun i₂ => Fin.addCases (0 : Fin m → ℝ) ((0 : Matrix (Fin 0) (Fin 0) ℝ) i₂) j) i) =
          (N : Matrix (Fin (n + 0)) (Fin (m + 0)) ℝ) := by
    ext i j
    change Fin.addCases (fun i₁ => Fin.addCases (N i₁) (0 : Fin 0 → ℝ) (Fin.castAdd 0 j))
        (fun i₂ => Fin.addCases (0 : Fin m → ℝ) ((0 : Matrix (Fin 0) (Fin 0) ℝ) i₂)
          (Fin.castAdd 0 j)) (Fin.castAdd 0 i) = N i j
    rw [Fin.addCases_left, Fin.addCases_left]
  exact congrArg₂ (fun q z => (⟨m, n, _, q, z⟩ : Border _ _)) h2 h3 |>.trans (by rw [h1])
/-- A framing has the sign `1` or `-1` relative to the empty border. -/
theorem exists_hasRelSign_void (hb : IsFraming P D b) :
    ∃ s : ℤ, IsUnit s ∧ HasRelSign P D b voidBorder s := by
  have hD (ε : ℝ) : IsLinearMap ℝ fun u : (⊤ : Submodule ℝ (SectionClass baseAtlas)) =>
      extend P ε D u := ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨ε₀, h, h'⟩ := (hb.2.and (isFraming_voidBorder P D).2).exists
  rw [sobolevSpace_void, sobolevSpace_void] at h h'
  refine ⟨_, SingularInstanton.isUnit_relSign (hD ε₀) h h', .of_forall fun ε => ?_⟩
  rw [sobolevSpace_void, sobolevSpace_void,
    show extend P ε D = extend P ε₀ D from funext fun _ => Subsingleton.elim _ _]

/-- Complex framings give the orientation of the empty border. -/
theorem hasRelSign_complex (hc : IsComplexFraming P D J c) : HasRelSign P D c voidBorder 1 := by
  filter_upwards [hc.2, (isFraming_voidBorder P D).2] with ε hc he
  rw [sobolevSpace_void, sobolevSpace_void] at hc he ⊢
  obtain ⟨k, l, ψ, Q, N, h, hQ, hc⟩ := hc
  rw [h] at hc ⊢
  exact SingularInstanton.relSign_ofComplex_of_bijOn (J := mapClass J) ⟨fun _ _ =>
    Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩ (fun _ _ => mem_univ _)
      (fun _ _ => Subsingleton.elim _ _) ⟨fun _ _ => mem_univ _,
        fun _ _ _ _ _ => Subsingleton.elim _ _, fun u _ => ⟨u, mem_univ _,
          Subsingleton.elim _ _⟩⟩ hQ hc he ⟨rfl, rfl⟩

/-- Joined framings are carried into each other with the product of the signs relative to the empty
border. -/
theorem isTransportSign_void_iff {D : ℝ → ℝ → (ℝ → FramePair baseAtlas) → ℝ → FramePair baseAtlas}
    {r s s' t t' : ℤ} (hs : IsUnit s) (hs' : IsUnit s') (ht : IsUnit t) (ht' : IsUnit t')
    (hb : HasRelSign P E b voidBorder s) (hb' : HasRelSign P E' b' voidBorder s')
    (hc : HasRelSign P F c voidBorder t) (hc' : HasRelSign P F' c' voidBorder t') :
    IsTransportSign P D (fun _ => b.append b') (fun _ => c.append c') r ↔
      r = s * s' * (t * t') := by
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ T, TransportSign (fun r => extend P ε (D T r))
      (sobolevSpace P ε 1) (sobolevSpace P ε 0) (classForms baseAtlas)
      (classBorder (b.append b')) (classBorder (c.append c')) r ↔ r = s * s' * (t * t') := by
    filter_upwards [hb, hb', hc, hc'] with ε hb hb' hc hc' T
    have hop (D D' : (ℝ → FramePair baseAtlas) → ℝ → FramePair baseAtlas) :
      extend P ε D = extend P ε D' := funext fun _ => Subsingleton.elim _ _
    rw [hop _ (D T 0), sobolevSpace_void, sobolevSpace_void] at hb hb' hc hc'
    rw [sobolevSpace_void, sobolevSpace_void, classBorder_append, classBorder_append]
    exact SingularInstanton.transportSign_iff_of_subsingleton rfl (hs.mul hs').ne_zero
      (SingularInstanton.relSign_append_eq_of_subsingleton rfl rfl hs.ne_zero hs'.ne_zero hb hb')
      (SingularInstanton.relSign_append_eq_of_subsingleton rfl rfl ht.ne_zero ht'.ne_zero hc hc')
  refine ⟨fun h => ?_, fun h => key.mono fun ε h' => .of_forall fun T => (h' T).2 h⟩
  obtain ⟨ε, h, h'⟩ := (h.and key).exists
  obtain ⟨T, h⟩ := h.exists
  exact (h' T).1 h

end InstantonFloer.Admissible.VoidCylinder

end
