import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Joint spectra of triangular families and of tensor products

Two commuting families of endomorphisms of a finite-dimensional space over an algebraically
closed field, of which the second preserves the summands of a grading by an ordered set and the
first differs from it by maps to the summands of larger degree, have joint generalised eigenspaces
of the same dimensions.  For the Cauchy products `∑ a (i, s) ⊗ b (i, t)`, `s + t = n`, of two
commuting families on `V` and `W`, the dimension of the joint generalised eigenspace of `p` is the
sum of the products of the dimensions over the pairs of eigenvalues with Cauchy product `p`.

## Main statements

* `Module.End.finrank_iInf_maxGenEigenspace_of_triangular`.
* `Module.End.finrank_iInf_maxGenEigenspace_tensor`.
-/

open Module TensorProduct

namespace Module.End

variable {K M V W X I Q : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module K W]

/-- The dimension of the supremum of finitely many members of an independent family is the sum of
their dimensions. -/
theorem finrank_sup_of_iSupIndep [FiniteDimensional K M] {ι : Type*} {N : ι → Submodule K M}
    (h : iSupIndep N) (s : Finset ι) :
    finrank K ↥(s.sup N) = ∑ i ∈ s, finrank K (N i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hd : Disjoint (N a) (s.sup N) := by
      rw [Finset.sup_eq_iSup]
      exact h.disjoint_biSup (by simpa using ha)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (N a) (s.sup N)
    rw [hd.eq_bot, finrank_bot, add_zero, ih] at h1
    rw [Finset.sup_insert, Finset.sum_insert ha, h1]

section Joint

variable {f : X → End K M}

/-- The joint generalised eigenspaces of a commuting family are independent. -/
theorem iSupIndep_iInf_maxGenEigenspace_of_commute (hf : ∀ x y, Commute (f x) (f y)) :
    iSupIndep fun p : X → K => ⨅ x, (f x).maxGenEigenspace (p x) :=
  independent_iInf_maxGenEigenspace_of_forall_mapsTo f fun x y _ =>
    mapsTo_maxGenEigenspace_of_comm (hf y x) _

/-- The joint generalised eigenspaces of a commuting family span a finite-dimensional space over
an algebraically closed field. -/
theorem iSup_iInf_maxGenEigenspace_eq_top_of_commute [IsAlgClosed K] [FiniteDimensional K M]
    (hf : ∀ x y, Commute (f x) (f y)) :
    ⨆ p : X → K, ⨅ x, (f x).maxGenEigenspace (p x) = ⊤ :=
  iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f
    (fun x y _ => mapsTo_maxGenEigenspace_of_comm (hf y x) _)
    fun x => iSup_maxGenEigenspace_eq_top (f x)

/-- A commuting family has only finitely many joint eigenvalues. -/
theorem finite_setOf_iInf_maxGenEigenspace_ne_bot [FiniteDimensional K M]
    (hf : ∀ x y, Commute (f x) (f y)) :
    {p : X → K | (⨅ x, (f x).maxGenEigenspace (p x)) ≠ ⊥}.Finite :=
  Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_iInf_maxGenEigenspace_of_commute hf)

/-- Over a set of joint eigenvalues that contains all of them the dimensions add up to that of
the space. -/
theorem sum_finrank_iInf_maxGenEigenspace [IsAlgClosed K] [FiniteDimensional K M]
    (hf : ∀ x y, Commute (f x) (f y)) {P : Finset (X → K)}
    (hP : ∀ p, (⨅ x, (f x).maxGenEigenspace (p x)) ≠ ⊥ → p ∈ P) :
    ∑ p ∈ P, finrank K ↥(⨅ x, (f x).maxGenEigenspace (p x)) = finrank K M := by
  set L := fun p : X → K => ⨅ x, (f x).maxGenEigenspace (p x) with hL
  have h : P.sup L = ⊤ := by
    rw [eq_top_iff, ← iSup_iInf_maxGenEigenspace_eq_top_of_commute hf]
    refine iSup_le fun p => ?_
    by_cases hp : L p = ⊥
    · exact hp.le.trans bot_le
    · exact Finset.le_sup (f := L) (hP p hp)
  rw [← finrank_sup_of_iSupIndep (iSupIndep_iInf_maxGenEigenspace_of_commute hf), h, finrank_top]

/-- A map intertwining two families on a stable subspace carries generalised eigenvectors to
generalised eigenvectors. -/
theorem apply_mem_iInf_maxGenEigenspace {g : X → End K V} {p : X → K} (π : M →ₗ[K] V)
    {S : Submodule K M} (hS : ∀ x, ∀ v ∈ S, f x v ∈ S) (hπ : ∀ x, ∀ v ∈ S, π (f x v) = g x (π v))
    {v : M} (hv : v ∈ (⨅ x, (f x).maxGenEigenspace (p x)) ⊓ S) :
    π v ∈ ⨅ x, (g x).maxGenEigenspace (p x) := by
  obtain ⟨hvp, hvS⟩ := Submodule.mem_inf.1 hv
  rw [mem_iInf_maxGenEigenspace_iff] at hvp ⊢
  intro x
  obtain ⟨k, hk⟩ := hvp x
  refine ⟨k, ?_⟩
  have key : ∀ k : ℕ, ((f x - p x • 1) ^ k) v ∈ S ∧
      π (((f x - p x • 1) ^ k) v) = ((g x - p x • 1) ^ k) (π v) := by
    intro k
    induction k with
    | zero => exact ⟨hvS, rfl⟩
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      refine ⟨sub_mem (hS x _ ih.1) (S.smul_mem _ ih.1), ?_⟩
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
        map_smul, hπ x _ ih.1, ih.2]
  rw [← (key k).2, hk, map_zero]

end Joint

section Triangular

variable [PartialOrder Q] {f g : X → End K M} {G : Q → Submodule K M}

/-- On the sum of finitely many summands that is closed upwards, a triangular family has no more
joint generalised eigenvectors than its diagonal part has on the summands. -/
theorem finrank_iInf_maxGenEigenspace_inf_sup_le [FiniteDimensional K M]
    (hG : iSupIndep G) (hGtop : ⨆ h, G h = ⊤)
    (hg : ∀ x h, ∀ v ∈ G h, g x v ∈ G h)
    (hfg : ∀ x h, ∀ v ∈ G h, f x v - g x v ∈ ⨆ h' ∈ Set.Ioi h, G h') (p : X → K)
    (s : Finset Q) (hs : ∀ h ∈ s, ∀ h', h < h' → G h' ≠ ⊥ → h' ∈ s) :
    finrank K ↥((⨅ x, (f x).maxGenEigenspace (p x)) ⊓ s.sup G) ≤
      ∑ h ∈ s, finrank K ↥((⨅ x, (g x).maxGenEigenspace (p x)) ⊓ G h) := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨m, hm, hmin⟩ := s.exists_minimal hne
  set t := s.erase m with ht
  set L := ⨅ x, (f x).maxGenEigenspace (p x) with hL
  set L' := ⨅ x, (g x).maxGenEigenspace (p x) with hL'
  have hnlt : ∀ a ∈ s, ¬ a < m := fun a ha hlt => hlt.not_ge (hmin ha hlt.le)
  have htu : ∀ h ∈ t, ∀ h', h < h' → G h' ≠ ⊥ → h' ∈ t := fun a ha h' hlt hne' =>
    Finset.mem_erase.2 ⟨fun e => hnlt a (Finset.mem_of_mem_erase ha) (e ▸ hlt),
      hs a (Finset.mem_of_mem_erase ha) h' hlt hne'⟩
  have hlow : ∀ a ∈ s, (⨆ h' ∈ Set.Ioi a, G h') ≤ t.sup G := fun a ha => iSup₂_le fun h' hlt => by
    by_cases hb : G h' = ⊥
    · exact hb.le.trans bot_le
    · refine Finset.le_sup (f := G) (Finset.mem_erase.2 ⟨fun e => ?_, hs a ha h' hlt hb⟩)
      exact hnlt a ha (e ▸ hlt)
  have hts : s.sup G = G m ⊔ t.sup G := by
    rw [ht, ← Finset.sup_insert, Finset.insert_erase hm]
  have hC : IsCompl (G m) (⨆ h ∈ {h | h ≠ m}, G h) := by
    refine ⟨hG m, codisjoint_iff_le_sup.2 ?_⟩
    rw [← hGtop]
    refine iSup_le fun h => ?_
    rcases eq_or_ne h m with rfl | hne'
    · exact le_sup_left
    · exact le_trans (le_biSup G (show h ∈ {h | h ≠ m} from hne')) le_sup_right
  set π : End K M := (G m).subtype ∘ₗ (G m).projectionOnto _ hC with hπ
  have hπm : ∀ v ∈ G m, π v = v := fun v hv =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hC ⟨v, hv⟩)
  have hπt : ∀ v ∈ t.sup G, π v = 0 := fun v hv => by
    have hle : t.sup G ≤ ⨆ h ∈ {h | h ≠ m}, G h :=
      Finset.sup_le fun h hh => le_biSup G (show h ∈ {h | h ≠ m} from Finset.ne_of_mem_erase hh)
    rw [hπ, LinearMap.comp_apply, (Submodule.projectionOnto_apply_eq_zero_iff hC).2 (hle hv),
      map_zero]
  have hft : ∀ x, ∀ v ∈ t.sup G, f x v ∈ t.sup G := fun x => by
    show t.sup G ≤ (t.sup G).comap (f x)
    refine Finset.sup_le fun a ha v hv => ?_
    rw [Submodule.mem_comap, ← sub_add_cancel (f x v) (g x v)]
    exact add_mem (hlow a (Finset.mem_of_mem_erase ha) (hfg x a v hv))
      (Finset.le_sup (f := G) ha (hg x a v hv))
  have hfm : ∀ x, ∀ v ∈ G m, f x v - g x v ∈ t.sup G := fun x v hv => hlow m hm (hfg x m v hv)
  have hfs : ∀ x, ∀ v ∈ s.sup G, f x v ∈ s.sup G ∧ π (f x v) = g x (π v) := by
    intro x v hv
    rw [hts] at hv ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    have ha' : f x a = g x a + (f x a - g x a) := by abel
    refine ⟨?_, ?_⟩
    · rw [map_add, ha']
      exact add_mem (add_mem (Submodule.mem_sup_left (hg x m a ha))
        (Submodule.mem_sup_right (hfm x a ha))) (Submodule.mem_sup_right (hft x b hb))
    · rw [map_add, map_add, map_add, ha', map_add, hπt _ (hfm x a ha), hπt _ (hft x b hb),
        hπt _ hb, hπm _ (hg x m a ha), hπm _ ha]
      simp
  -- the component in `G m` of an eigenvector, and the kernel of taking it
  set φ := π ∘ₗ (L ⊓ s.sup G).subtype with hφ
  have hrange : LinearMap.range φ ≤ L' ⊓ G m := by
    rintro _ ⟨v, rfl⟩
    exact ⟨apply_mem_iInf_maxGenEigenspace π (fun x w hw => (hfs x w hw).1)
      (fun x w hw => (hfs x w hw).2) v.2, ((G m).projectionOnto _ hC _).2⟩
  have hker : (LinearMap.ker φ).map (L ⊓ s.sup G).subtype ≤ L ⊓ t.sup G := by
    rintro _ ⟨⟨v, hv⟩, hk, rfl⟩
    obtain ⟨hvL, hvs⟩ := Submodule.mem_inf.1 hv
    rw [hts] at hvs
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hvs
    have h0 : a = 0 := by
      have hk' : π (a + b) = 0 := hk
      rwa [map_add, hπt _ hb, hπm _ ha, add_zero] at hk'
    refine ⟨hvL, ?_⟩
    simpa [h0] using hb
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have h1 := Submodule.finrank_mono hrange
  have h2 := Submodule.finrank_mono hker
  rw [Submodule.finrank_map_subtype_eq] at h2
  have h3 := ih t (Finset.erase_ssubset hm) htu
  rw [← Finset.insert_erase hm, Finset.sum_insert (Finset.notMem_erase m s),
    Finset.insert_erase hm]
  rw [← ht]
  omega

/-- **Triangular families have the spectrum of their diagonal.**  If the commuting family `g`
preserves the summands of a grading by an ordered set and the commuting family `f` differs from it
by maps from each summand to those of larger degree, their joint generalised eigenspaces have the
same dimensions. -/
theorem finrank_iInf_maxGenEigenspace_of_triangular [IsAlgClosed K] [FiniteDimensional K M]
    (hf : ∀ x y, Commute (f x) (f y)) (hg' : ∀ x y, Commute (g x) (g y))
    (hG : iSupIndep G) (hGtop : ⨆ h, G h = ⊤)
    (hg : ∀ x h, ∀ v ∈ G h, g x v ∈ G h)
    (hfg : ∀ x h, ∀ v ∈ G h, f x v - g x v ∈ ⨆ h' ∈ Set.Ioi h, G h') (p : X → K) :
    finrank K ↥(⨅ x, (f x).maxGenEigenspace (p x)) =
      finrank K ↥(⨅ x, (g x).maxGenEigenspace (p x)) := by
  classical
  set s := (Submodule.finite_ne_bot_of_iSupIndep hG).toFinset with hs
  have htop : s.sup G = ⊤ := by
    rw [eq_top_iff, ← hGtop]
    refine iSup_le fun h => ?_
    by_cases hb : G h = ⊥
    · exact hb.le.trans bot_le
    · exact Finset.le_sup (f := G) ((Set.Finite.mem_toFinset _).2 hb)
  have hle : ∀ r : X → K, finrank K ↥(⨅ x, (f x).maxGenEigenspace (r x)) ≤
      finrank K ↥(⨅ x, (g x).maxGenEigenspace (r x)) := fun r => by
    have h := finrank_iInf_maxGenEigenspace_inf_sup_le hG hGtop hg hfg r s
      fun a _ h' _ hne => (Set.Finite.mem_toFinset _).2 hne
    rw [htop, inf_top_eq, ← finrank_sup_of_iSupIndep (hG.mono fun h => inf_le_right) s] at h
    exact h.trans (Submodule.finrank_mono (Finset.sup_le fun _ _ => inf_le_left))
  by_contra hne
  set P := insert p ((finite_setOf_iInf_maxGenEigenspace_ne_bot hf).toFinset ∪
    (finite_setOf_iInf_maxGenEigenspace_ne_bot hg').toFinset) with hP
  have hlt := Finset.sum_lt_sum (s := P) (fun r _ => hle r)
    ⟨p, Finset.mem_insert_self p _, lt_of_le_of_ne (hle p) hne⟩
  rw [sum_finrank_iInf_maxGenEigenspace hf fun r hr => Finset.mem_insert_of_mem
      (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hr)),
    sum_finrank_iInf_maxGenEigenspace hg' fun r hr => Finset.mem_insert_of_mem
      (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hr))] at hlt
  exact lt_irrefl _ hlt

end Triangular

section Tensor

variable {a : I × ℕ → End K V} {b : I × ℕ → End K W}

/-- The tensor product of maps commutes when both factors do. -/
theorem commute_map {a₁ a₂ : End K V} {b₁ b₂ : End K W} (ha : Commute a₁ a₂)
    (hb : Commute b₁ b₂) :
    Commute (TensorProduct.map a₁ b₁) (TensorProduct.map a₂ b₂) := by
  show _ * _ = _ * _
  rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, ha.eq, hb.eq]

/-- The Cauchy products of two commuting families commute. -/
theorem commute_sum_map (ha : ∀ x y, Commute (a x) (a y)) (hb : ∀ x y, Commute (b x) (b y))
    (x y : I × ℕ) :
    Commute (∑ st ∈ Finset.antidiagonal x.2,
        TensorProduct.map (a (x.1, st.1)) (b (x.1, st.2)))
      (∑ st ∈ Finset.antidiagonal y.2, TensorProduct.map (a (y.1, st.1)) (b (y.1, st.2))) :=
  Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    commute_map (ha _ _) (hb _ _)

/-- A difference of tensor products of maps approximated by scalars up to commuting nilpotents is
nilpotent. -/
theorem isNilpotent_map_sub_smul {A : End K V} {B : End K W} {r r' : K}
    (hA : IsNilpotent (A - r • 1)) (hB : IsNilpotent (B - r' • 1)) :
    IsNilpotent (TensorProduct.map A B - (r * r') • (1 : End K (V ⊗[K] W))) := by
  have h : TensorProduct.map A B - (r * r') • (1 : End K (V ⊗[K] W)) =
      TensorProduct.map (A - r • 1) B + r • TensorProduct.map (1 : End K V) (B - r' • 1) := by
    refine TensorProduct.ext' fun v w => ?_
    simp [TensorProduct.sub_tmul, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul', smul_smul,
      smul_sub]
  rw [h]
  refine Commute.isNilpotent_add ?_ ?_ (IsNilpotent.smul ?_ r)
  · exact (commute_map (Commute.one_right _)
      ((Commute.refl B).sub_right ((Commute.one_right B).smul_right r'))).smul_right r
  · obtain ⟨k, hk⟩ := hA
    exact ⟨k, by rw [TensorProduct.map_pow, hk, TensorProduct.map_zero_left]⟩
  · obtain ⟨k, hk⟩ := hB
    exact ⟨k, by rw [TensorProduct.map_pow, hk, TensorProduct.map_zero_right]⟩

/-- A sum of commuting operators minus the sum of scalars that approximate them up to nilpotents
is nilpotent. -/
theorem isNilpotent_sum_sub_smul {ι : Type*} (s : Finset ι) {T : ι → End K M} {c : ι → K}
    (hnil : ∀ i ∈ s, IsNilpotent (T i - c i • 1)) (hcomm : ∀ i j, Commute (T i) (T j)) :
    IsNilpotent ((∑ i ∈ s, T i) - (∑ i ∈ s, c i) • (1 : End K M)) := by
  rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
  exact Commute.isNilpotent_sum hnil fun i j _ _ =>
    ((hcomm i j).sub_right ((Commute.one_right _).smul_right _)).sub_left
      (((Commute.one_left _).sub_right ((Commute.one_left _).smul_right _)).smul_left _)

/-- A generalised eigenspace of a stable subspace: a restricted operator minus its eigenvalue is
nilpotent. -/
theorem isNilpotent_restrict_sub_smul [FiniteDimensional K V] {A : End K V} {r : K}
    {U : Submodule K V} (hU : U ≤ A.maxGenEigenspace r) (hAU : ∀ v ∈ U, A v ∈ U) :
    IsNilpotent (A.restrict hAU - r • 1) := by
  refine ⟨finrank K V, LinearMap.ext fun u => Subtype.ext ?_⟩
  have hpow : ∀ (k : ℕ) (w : U), (((A.restrict hAU - r • 1) ^ k) w : V) =
      ((A - r • 1) ^ k) w := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w
      rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ih]
      rfl
  have h := hU u.2
  rw [maxGenEigenspace_eq_genEigenspace_finrank, mem_genEigenspace_nat] at h
  rw [hpow, LinearMap.mem_ker.1 h]
  rfl

/-- A map intertwining an operator with one whose difference from a scalar is nilpotent lands in
the generalised eigenspace of the scalar. -/
theorem apply_mem_maxGenEigenspace_of_isNilpotent {S : End K M} {T : End K V} {c : K}
    (ι : M →ₗ[K] V) (hι : ∀ u, ι (S u) = T (ι u)) (hS : IsNilpotent (S - c • 1)) (u : M) :
    ι u ∈ T.maxGenEigenspace c := by
  obtain ⟨k, hk⟩ := hS
  refine (mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩
  have hpow : ∀ (k : ℕ) w, ι (((S - c • 1) ^ k) w) = ((T - c • 1) ^ k) (ι w) := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w
      rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ih]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
        map_smul, hι]
  rw [← hpow, hk, LinearMap.zero_apply, map_zero]

/-- The Cauchy product of commuting families on stable subspaces of generalised eigenvectors
differs from the Cauchy product of the eigenvalues by a nilpotent. -/
theorem isNilpotent_sum_map_sub_smul (ha : ∀ x y, Commute (a x) (a y))
    (hb : ∀ x y, Commute (b x) (b y)) {r r' : I × ℕ → K}
    (hA : ∀ x, IsNilpotent (a x - r x • 1)) (hB : ∀ x, IsNilpotent (b x - r' x • 1))
    (i : I) (n : ℕ) :
    IsNilpotent ((∑ st ∈ Finset.antidiagonal n, TensorProduct.map (a (i, st.1)) (b (i, st.2))) -
      (∑ st ∈ Finset.antidiagonal n, r (i, st.1) * r' (i, st.2)) • (1 : End K (V ⊗[K] W))) :=
  isNilpotent_sum_sub_smul (M := V ⊗[K] W) (Finset.antidiagonal n)
    (T := fun st => TensorProduct.map (a (i, st.1)) (b (i, st.2)))
    (c := fun st => r (i, st.1) * r' (i, st.2))
    (fun st _ => isNilpotent_map_sub_smul (hA (i, st.1)) (hB (i, st.2)))
    fun st st' => commute_map (ha (i, st.1) (i, st'.1)) (hb (i, st.2) (i, st'.2))

/-- A tensor product of joint generalised eigenspaces lies in that of the Cauchy product of the
eigenvalues. -/
theorem range_map_subtype_le [FiniteDimensional K V] [FiniteDimensional K W]
    (ha : ∀ x y, Commute (a x) (a y)) (hb : ∀ x y, Commute (b x) (b y)) (r r' : I × ℕ → K) :
    LinearMap.range (TensorProduct.map (⨅ x, (a x).maxGenEigenspace (r x)).subtype
        (⨅ x, (b x).maxGenEigenspace (r' x)).subtype) ≤
      ⨅ x : I × ℕ, maxGenEigenspace (∑ st ∈ Finset.antidiagonal x.2,
          TensorProduct.map (a (x.1, st.1)) (b (x.1, st.2)))
        (∑ st ∈ Finset.antidiagonal x.2, r (x.1, st.1) * r' (x.1, st.2)) := by
  set Va := ⨅ x, (a x).maxGenEigenspace (r x) with hVa
  set Wb := ⨅ x, (b x).maxGenEigenspace (r' x) with hWb
  have hVle : ∀ x, Va ≤ (a x).maxGenEigenspace (r x) := fun x => iInf_le _ x
  have hWle : ∀ x, Wb ≤ (b x).maxGenEigenspace (r' x) := fun x => iInf_le _ x
  have hav : ∀ x, ∀ v ∈ Va, a x v ∈ Va := fun x v hv => by
    simp only [hVa, Submodule.mem_iInf] at hv ⊢
    exact fun y => mapsTo_maxGenEigenspace_of_comm (ha y x) _ (hv y)
  have hbw : ∀ x, ∀ w ∈ Wb, b x w ∈ Wb := fun x w hw => by
    simp only [hWb, Submodule.mem_iInf] at hw ⊢
    exact fun y => mapsTo_maxGenEigenspace_of_comm (hb y x) _ (hw y)
  let a' : I × ℕ → End K Va := fun x => (a x).restrict (hav x)
  let b' : I × ℕ → End K Wb := fun x => (b x).restrict (hbw x)
  have ha' : ∀ x y, Commute (a' x) (a' y) := fun x y => LinearMap.ext fun v =>
    Subtype.ext (LinearMap.congr_fun (ha x y).eq (v : V))
  have hb' : ∀ x y, Commute (b' x) (b' y) := fun x y => LinearMap.ext fun w =>
    Subtype.ext (LinearMap.congr_fun (hb x y).eq (w : W))
  have hA' : ∀ x, IsNilpotent (a' x - r x • 1) := fun x =>
    isNilpotent_restrict_sub_smul (hVle x) (hav x)
  have hB' : ∀ x, IsNilpotent (b' x - r' x • 1) := fun x =>
    isNilpotent_restrict_sub_smul (hWle x) (hbw x)
  rintro _ ⟨u, rfl⟩
  rw [Submodule.mem_iInf]
  intro x
  refine apply_mem_maxGenEigenspace_of_isNilpotent _ (fun w => ?_)
    (isNilpotent_sum_map_sub_smul ha' hb' hA' hB' x.1 x.2) u
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun st _ => ?_
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp]
  rfl

/-- **The spectrum of a tensor product.**  Over an algebraically closed field the joint
generalised eigenspace of `p` of the Cauchy products `∑ a (i, s) ⊗ b (i, t)`, `s + t = n`, of two
commuting families has as dimension the sum of the products of the dimensions of the joint
generalised eigenspaces of the eigenvalues whose Cauchy product is `p`. -/
theorem finrank_iInf_maxGenEigenspace_tensor [IsAlgClosed K] [FiniteDimensional K V]
    [FiniteDimensional K W] (ha : ∀ x y, Commute (a x) (a y))
    (hb : ∀ x y, Commute (b x) (b y)) (p : I × ℕ → K) :
    finrank K ↥(⨅ x : I × ℕ, maxGenEigenspace (∑ st ∈ Finset.antidiagonal x.2,
        TensorProduct.map (a (x.1, st.1)) (b (x.1, st.2))) (p x)) =
      ∑ᶠ rr ∈ {rr : (I × ℕ → K) × (I × ℕ → K) |
          (fun x => ∑ st ∈ Finset.antidiagonal x.2, rr.1 (x.1, st.1) * rr.2 (x.1, st.2)) = p},
        finrank K ↥(⨅ x, (a x).maxGenEigenspace (rr.1 x)) *
          finrank K ↥(⨅ x, (b x).maxGenEigenspace (rr.2 x)) := by
  classical
  set A := fun r : I × ℕ → K => ⨅ x, (a x).maxGenEigenspace (r x) with hA
  set B := fun r : I × ℕ → K => ⨅ x, (b x).maxGenEigenspace (r x) with hB
  set L := fun r : I × ℕ → K => ⨅ x : I × ℕ, maxGenEigenspace (∑ st ∈ Finset.antidiagonal x.2,
    TensorProduct.map (a (x.1, st.1)) (b (x.1, st.2))) (r x) with hL
  set γ := fun (rr : (I × ℕ → K) × (I × ℕ → K)) (x : I × ℕ) =>
    ∑ st ∈ Finset.antidiagonal x.2, rr.1 (x.1, st.1) * rr.2 (x.1, st.2) with hγ
  set E := fun rr : (I × ℕ → K) × (I × ℕ → K) =>
    LinearMap.range (TensorProduct.map (A rr.1).subtype (B rr.2).subtype) with hE
  have hEL : ∀ rr, E rr ≤ L (γ rr) := fun rr => range_map_subtype_le ha hb rr.1 rr.2
  have hLind : iSupIndep L := iSupIndep_iInf_maxGenEigenspace_of_commute (commute_sum_map ha hb)
  set SA := (finite_setOf_iInf_maxGenEigenspace_ne_bot ha).toFinset with hSA
  set SB := (finite_setOf_iInf_maxGenEigenspace_ne_bot hb).toFinset with hSB
  have hmemA : ∀ r, A r ≠ ⊥ → r ∈ SA := fun r h => (Set.Finite.mem_toFinset _).2 h
  have hmemB : ∀ r, B r ≠ ⊥ → r ∈ SB := fun r h => (Set.Finite.mem_toFinset _).2 h
  have hEtop : (SA ×ˢ SB).sup E = ⊤ := by
    rw [eq_top_iff]
    intro z hz
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add u v hu hv => exact add_mem hu hv
    | tmul v w =>
      have hv : v ∈ ⨆ r, A r := (iSup_iInf_maxGenEigenspace_eq_top_of_commute ha).symm ▸
        Submodule.mem_top
      have hw : w ∈ ⨆ r, B r := (iSup_iInf_maxGenEigenspace_eq_top_of_commute hb).symm ▸
        Submodule.mem_top
      induction hv using Submodule.iSup_induction' with
      | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
      | add u u' _ _ hu hu' => rw [TensorProduct.add_tmul]; exact add_mem hu hu'
      | mem r u hu =>
        induction hw using Submodule.iSup_induction' with
        | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
        | add y y' _ _ hy hy' => rw [TensorProduct.tmul_add]; exact add_mem hy hy'
        | mem r' y hy =>
          by_cases h : A r = ⊥
          · have hu0 : u = 0 := by simpa [h] using hu
            rw [hu0, TensorProduct.zero_tmul]; exact zero_mem _
          by_cases h' : B r' = ⊥
          · have hy0 : y = 0 := by simpa [h'] using hy
            rw [hy0, TensorProduct.tmul_zero]; exact zero_mem _
          exact Finset.le_sup (f := E)
            (Finset.mem_product.2 ⟨hmemA r h, hmemB r' h'⟩ : (r, r') ∈ SA ×ˢ SB)
            ⟨(⟨u, hu⟩ : A r) ⊗ₜ (⟨y, hy⟩ : B r'), TensorProduct.map_tmul _ _ _ _⟩
  set d := fun rr : (I × ℕ → K) × (I × ℕ → K) => finrank K (A rr.1) * finrank K (B rr.2) with hd
  set F := fun r => (SA ×ˢ SB).filter fun rr => γ rr = r with hF
  have hEd : ∀ rr, finrank K (E rr) ≤ d rr := fun rr =>
    (LinearMap.finrank_range_le _).trans (finrank_tensorProduct (R := K) (S := K)).le
  -- an independent family refining a spanning family is made of sums of its members
  have hLeq : ∀ r, L r = (F r).sup E := by
    intro r
    refine le_antisymm (fun z hz => ?_) (Finset.sup_le fun rr hrr => by
      rw [hF, Finset.mem_filter] at hrr
      exact hrr.2 ▸ hEL rr)
    have hz' : z ∈ (F r).sup E ⊔ ⨆ r' ∈ {r' | r' ≠ r}, L r' := by
      have hsplit : (SA ×ˢ SB).sup E ≤ (F r).sup E ⊔ ⨆ r' ∈ {r' | r' ≠ r}, L r' := by
        refine Finset.sup_le fun rr hrr => ?_
        by_cases h : γ rr = r
        · exact le_trans (Finset.le_sup (f := E) (Finset.mem_filter.2 ⟨hrr, h⟩)) le_sup_left
        · exact le_trans ((hEL rr).trans (le_biSup L (show γ rr ∈ {r' | r' ≠ r} from h)))
            le_sup_right
      exact hsplit (hEtop.symm ▸ Submodule.mem_top)
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hz'
    have huL : u ∈ L r := (Finset.sup_le (f := E) fun rr hrr => by
      rw [hF, Finset.mem_filter] at hrr
      exact hrr.2 ▸ hEL rr) hu
    rw [(Submodule.disjoint_def.1 (hLind r)) v ((Submodule.add_mem_iff_right _ huL).1 hz) hv,
      add_zero]
    exact hu
  have hle : ∀ r, finrank K (L r) ≤ ∑ rr ∈ F r, d rr := fun r => by
    rw [hLeq r]
    refine le_trans ?_ (Finset.sum_le_sum fun rr _ => hEd rr)
    induction F r using Finset.induction with
    | empty => simp
    | insert e s he ih =>
      rw [Finset.sup_insert, Finset.sum_insert he]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega)
  have key : finrank K (L p) = ∑ rr ∈ F p, d rr := by
    by_contra hne
    set P := insert p ((SA ×ˢ SB).image γ) with hP
    have hlt := Finset.sum_lt_sum (s := P) (fun r _ => hle r)
      ⟨p, Finset.mem_insert_self p _, lt_of_le_of_ne (hle p) hne⟩
    have hmaps : ∀ rr ∈ SA ×ˢ SB, γ rr ∈ P := fun rr hrr =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem γ hrr)
    rw [sum_finrank_iInf_maxGenEigenspace (commute_sum_map ha hb) (P := P), hF,
      Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product] at hlt
    · simp only [hd] at hlt
      erw [← Finset.sum_mul_sum SA SB (fun r => finrank K (A r)) (fun r => finrank K (B r))] at hlt
      rw [sum_finrank_iInf_maxGenEigenspace ha hmemA,
        sum_finrank_iInf_maxGenEigenspace hb hmemB, finrank_tensorProduct] at hlt
      exact lt_irrefl _ hlt
    · intro r hr
      by_contra hrP
      refine hr ((hLeq r).trans ?_)
      rw [show F r = ∅ from Finset.filter_eq_empty_iff.2 fun rr hrr h => hrP (h ▸ hmaps rr hrr),
        Finset.sup_empty]
  refine key.trans (finsum_mem_eq_sum_of_inter_support_eq d ?_).symm
  ext rr
  simp only [hF, Finset.coe_filter, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support,
    Finset.mem_product]
  refine ⟨fun h => ⟨⟨⟨hmemA _ fun h0 => h.2 ?_, hmemB _ fun h0 => h.2 ?_⟩, h.1⟩, h.2⟩,
    fun h => ⟨h.1.2, h.2⟩⟩
  · simp [hd, h0]
  · simp [hd, h0]

end Tensor

end Module.End
