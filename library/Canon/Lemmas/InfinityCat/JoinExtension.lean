import Canon.Lemmas.InfinityCat.FamilyExtension
import Canon.Lemmas.InfinityCat.JoinCube

/-!
# Extending a family over a join

A coherent family on the chains of the join `Δ[n + 1] ⋆ P` that miss a level extends over the
join as soon as it is given on the chains of paths through all the levels and, compatibly, on
those that continue into the cone on each chain of `P`.

## Main definitions and results

* `InfinityCat.ConeCylinder.baseChain`, `InfinityCat.ConeCylinder.lastCone`;
* `InfinityCat.ConeCylinder.exists_join_extension`.
-/

universe v u w

open CategoryTheory Simplicial SimplicialCategory Opposite CoherentNerve

namespace InfinityCat.ConeCylinder

section Chain

variable {P : Type u} [Category.{v} P] {n m l : ℕ}

/-- A chain of `P` at the last level. -/
def baseChain (n : ℕ) (ρ : ComposableArrows P m) :
    ComposableArrows (WithInitial P × Fin (n + 2)) m :=
  (ρ ⋙ WithInitial.incl).prod' ((Functor.const _).obj (Fin.last (n + 1)))

/-- The cone on a chain of `P` at the last level. -/
def lastCone (n : ℕ) (ρ : ComposableArrows P m) :
    ComposableArrows (WithInitial P × Fin (n + 2)) (m + 1) :=
  (conePointFunctor m ⋙ WithInitial.map ρ).prod' ((Functor.const _).obj (Fin.last (n + 1)))

/-- A chain of `P` at the last level is one of the faces. -/
theorem baseChain_mem (ρ : ComposableArrows P m) :
    baseChain n ρ ∈ (joinFaces P n).obj (op ⦋m⦌) :=
  ⟨⟨0, fun _ h => Nat.succ_ne_zero n (congrArg (fun p => p.2.val) h)⟩, fun _ _ => rfl⟩

/-- The cone on a chain of `P` at the last level is one of the faces. -/
theorem lastCone_mem (ρ : ComposableArrows P m) :
    lastCone n ρ ∈ (joinFaces P n).obj (op ⦋m + 1⦌) :=
  ⟨⟨0, fun _ h => Nat.succ_ne_zero n (congrArg (fun p => p.2.val) h)⟩, fun _ _ => rfl⟩

/-- The chain of `P` in the join. -/
theorem joinChain_baseIncl (ρ : ComposableArrows P m) :
    (joinChain n ρ).whiskerLeft (SimplexCategory.toCat.map (baseIncl n m)).toFunctor =
      baseChain n ρ :=
  chain_ext (fun k => joinChain_obj_of_eq ρ (i := k) rfl) fun a b hab _ =>
    map_joinChain_heq ρ ((baseIncl n m).toOrderHom.monotone hab) hab rfl rfl

/-- The last level and the chain of `P` in the join form the cone on the chain. -/
theorem joinChain_coneIncl (ρ : ComposableArrows P m) :
    (joinChain n ρ).whiskerLeft (SimplexCategory.toCat.map (coneIncl n m)).toFunctor =
      lastCone n ρ := by
  have h : ∀ k : Fin (m + 2), toBase n m ((coneIncl n m).toOrderHom k) = k := fun k =>
    Fin.ext (show n + 1 + k.val - (n + 1) = k.val by omega)
  refine chain_ext (fun k => Prod.ext (congrArg (fun i => (WithInitial.map ρ).obj (conePoint m i))
    (h k)) (Fin.ext (show min (n + 1 + k.val) (n + 1) = n + 1 by omega))) fun a b hab _ => ?_
  have key : ∀ {X Y X' Y' : WithInitial (Fin (m + 1))} (_ : X = X') (_ : Y = Y') (f : X ⟶ Y)
      (f' : X' ⟶ Y'), HEq ((WithInitial.map ρ).map f) ((WithInitial.map ρ).map f') := by
    rintro _ _ _ _ rfl rfl f f'
    rw [Subsingleton.elim f f']
  exact key (congrArg (conePoint m) (h a)) (congrArg (conePoint m) (h b)) _ _

/-- A level of the join lies at the cone point. -/
theorem joinChain_obj_levelVertex (ρ : ComposableArrows P m) (a : Level.{w} (n + 1)) :
    (joinChain n ρ).obj (levelVertex n m a).down = (.star, a.down) :=
  joinChain_obj_of_le ρ (Nat.lt_succ_iff.1 a.down.isLt)

/-- A vertex of the chain of `P` lies at the last level. -/
theorem joinChain_obj_baseVertex (ρ : ComposableArrows P m) (j : Level.{w} m) :
    (joinChain n ρ).obj (baseVertex n m j).down = (.of (ρ.obj j.down), Fin.last (n + 1)) :=
  joinChain_obj_of_eq ρ rfl

/-- A chain of `P` is known from the chain of levels followed by it. -/
theorem baseChain_injective {ρ ρ' : ComposableArrows P m} (h : joinChain n ρ = joinChain n ρ') :
    ρ = ρ' := by
  have h' : baseChain n ρ = baseChain n ρ' := by
    rw [← joinChain_baseIncl, ← joinChain_baseIncl, h]
  exact (mono_iff_injective ((inclMap P).app (op ⦋m⦌))).1 inferInstance
    (congrArg (fun y : ComposableArrows (WithInitial P × Fin (n + 2)) m =>
      (y ⋙ CategoryTheory.Prod.fst _ _ : ComposableArrows (WithInitial P) m)) h')

/-- An object of `P` is not the cone point. -/
theorem of_ne_star (p : P) : (WithInitial.of p : WithInitial P) ≠ .star := fun h => nomatch h

/-- The levels, as an embedding. -/
def levelEmb (n m : ℕ) : Level.{v} (n + 1) ↪o Level.{v} (n + 1 + (m + 1)) :=
  OrderEmbedding.ofMapLEIff (levelVertex n m) fun _ _ => Iff.rfl

/-- The chain of `P`, as an embedding. -/
def baseEmb (n m : ℕ) : Level.{v} m ↪o Level.{v} (n + 1 + (m + 1)) :=
  OrderEmbedding.ofMapLEIff (baseVertex n m) fun _ _ => Nat.add_le_add_iff_left

/-- A chain of paths between two levels stays in the levels. -/
theorem exists_push_levelVertex {a c : Level.{v} (n + 1)} {d : SimplexCategoryᵒᵖ}
    (s : (Chains (levelVertex n m a) (levelVertex n m c)).obj d) :
    ∃ q : (Chains a c).obj d, Chains.push (levelVertex n m) q = s := by
  refine ⟨Chains.pull (levelEmb n m) s, Chains.push_pull (levelEmb n m) s fun v hv => ?_⟩
  have h₀ : v ≤ levelVertex n m c := Chains.mem_support_le hv
  have h : v.down.val ≤ c.down.val := h₀
  exact ⟨⟨⟨v.down.val, by omega⟩⟩, rfl⟩

/-- A chain of paths between two vertices of the chain of `P` stays in it. -/
theorem exists_push_baseVertex {i j : Level.{v} m} {d : SimplexCategoryᵒᵖ}
    (s : (Chains (baseVertex n m i) (baseVertex n m j)).obj d) :
    ∃ u : (Chains i j).obj d, Chains.push (baseVertex n m) u = s := by
  refine ⟨Chains.pull (baseEmb n m) s, Chains.push_pull (baseEmb n m) s fun v hv => ?_⟩
  have h₀ : baseVertex n m i ≤ v := Chains.le_of_mem_support hv
  have h : n + 2 + i.down.val ≤ v.down.val := h₀
  have := v.down.isLt
  exact ⟨⟨⟨v.down.val - (n + 2), by omega⟩⟩,
    ULift.ext _ _ (Fin.ext (show n + 2 + (v.down.val - (n + 2)) = v.down.val by omega))⟩

end Chain

section Extension

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable {Q : Type (max u v)} [Category.{max u v} Q] {n m : ℕ}
variable {obj : WithInitial Q × Fin (n + 2) → C}

/-- A chain of paths of levels that avoids a level is known on the faces. -/
theorem isKnown_starChain_of_notMem {a b c : Level.{v} (n + 1)} {d : SimplexCategoryᵒᵖ}
    {s : (Chains a b).obj d} (hc : c ∉ Chains.support s) :
    Family.IsKnown (joinFaces Q n) (starChain Q n) s := fun l h hh =>
  ⟨⟨c.down, fun k e => hc ((show vertexMap h ⟨k⟩ = c from
    ULift.ext _ _ (congrArg Prod.snd e)) ▸ hh ⟨k⟩)⟩, (join Q (n + 1)).map h.op starChain_mem⟩

/-- A vertex of the join over a level at the cone point is that level. -/
theorem eq_levelVertex_of_obj_eq {ρ : ComposableArrows Q m} {v : Level.{v} (n + 1 + (m + 1))}
    {c : Fin (n + 2)} (h : (joinChain n ρ).obj v.down = (.star, c)) :
    v = levelVertex n m ⟨c⟩ := by
  rcases eq_levelVertex_or_baseVertex v with ⟨a, rfl⟩ | ⟨i, rfl⟩
  · exact congrArg _ (ULift.ext _ _
      (congrArg Prod.snd ((joinChain_obj_levelVertex ρ a).symm.trans h)))
  · exact nomatch congrArg Prod.fst ((joinChain_obj_baseVertex ρ i).symm.trans h)

/-- A chain of paths of the join that avoids a level is known on the faces. -/
theorem isKnown_joinChain_of_notMem {ρ : ComposableArrows Q m}
    {a b : Level.{v} (n + 1 + (m + 1))} {c : Level.{v} (n + 1)} {d : SimplexCategoryᵒᵖ}
    {s : (Chains a b).obj d} (hc : levelVertex n m c ∉ Chains.support s) :
    Family.IsKnown (joinFaces Q n) (joinChain n ρ) s := fun l h hh =>
  ⟨⟨c.down, fun k e => hc (eq_levelVertex_of_obj_eq.{v, u} (ρ := ρ) (v := vertexMap h ⟨k⟩) e ▸ hh ⟨k⟩)⟩,
    (join Q (n + 1)).map h.op (joinChain_mem ρ)⟩

/-- A known chain of paths of the join avoids a level. -/
theorem exists_notMem_of_isKnown {ρ : ComposableArrows Q m} {a b : Level.{v} (n + 1 + (m + 1))}
    {d : SimplexCategoryᵒᵖ} {s : (Chains a b).obj d}
    (hs : Family.IsKnown (joinFaces Q n) (joinChain n ρ) s) :
    ∃ c : Level.{v} (n + 1), levelVertex n m c ∉ Chains.support s := by
  obtain ⟨f, hf, hf'⟩ := Chains.exists_retraction s
  obtain ⟨⟨c, hc⟩, -⟩ := hs _ f hf
  refine ⟨⟨c⟩, fun hmem => hc (levelVertex.{v} n m ⟨c⟩).down ?_⟩
  exact (congrArg (fun v : Level.{v} _ => (joinChain n ρ).obj v.down) (hf' _ hmem)).trans
    (joinChain_obj_levelVertex ρ (⟨c⟩ : Level.{v} (n + 1)))

/-- The value on a chain of paths between levels in the join is the value among the levels. -/
theorem sigma_value_levels (F : CoherentNerve.Family (joinFaces Q n) obj)
    {ρ : ComposableArrows Q m} {a c : Level.{v} (n + 1)} {d : SimplexCategoryᵒᵖ}
    (q : (Chains a c).obj d)
    (h : Family.IsKnown (joinFaces Q n) (joinChain n ρ) (Chains.push (levelVertex n m) q))
    (h' : Family.IsKnown (joinFaces Q n) (starChain Q n) q) :
    (⟨_, _, F.value _ _ h⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, F.value _ q h'⟩ :=
  (F.value_push (levelsIncl n m) q h).trans (F.sigma_value_congr (joinChain_levelsIncl ρ) q _ h')

/-- The value on a chain of paths in the chain of `P` is that at the chain at the last level. -/
theorem sigma_value_base (F : CoherentNerve.Family (joinFaces Q n) obj)
    {ρ : ComposableArrows Q m} {i j : Level.{v} m} {d : SimplexCategoryᵒᵖ}
    (u : (Chains i j).obj d)
    (h : Family.IsKnown (joinFaces Q n) (joinChain n ρ) (Chains.push (baseVertex n m) u)) :
    (⟨_, _, F.value _ _ h⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨_, _, F.app ⟨baseChain n ρ, baseChain_mem ρ⟩ i j d u⟩ := by
  refine (F.value_push (baseIncl n m) u h).trans ?_
  refine (F.sigma_value_congr (joinChain_baseIncl ρ) u _
    (fun _ g _ => Subfunctor.map (joinFaces Q n) g.op (baseChain_mem ρ))).trans ?_
  exact congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
    (F.value_of_mem u _ (baseChain_mem ρ))

/-- The value on a chain of paths from the last level is that at the cone at the last level. -/
theorem sigma_value_lastCone (F : CoherentNerve.Family (joinFaces Q n) obj)
    {ρ : ComposableArrows Q m} {j : Level.{v} m} {d : SimplexCategoryᵒᵖ}
    (b : (Chains (cubeVertex n ⟨Fin.last (n + 1)⟩) (topVertex n)).obj d)
    (t : (Chains (apex m) (aboveApex m j)).obj d)
    (h : Family.IsKnown (joinFaces Q n) (joinChain n ρ) (glue b t)) :
    (⟨_, _, F.value _ _ h⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨_, _, F.app ⟨lastCone n ρ, lastCone_mem ρ⟩ (apex m) (aboveApex m j) d t⟩ := by
  have key : ∀ {p q : Σ a b : Level.{v} (n + 1 + (m + 1)), (Chains a b).obj d}, p = q →
      ∀ (hp : Family.IsKnown (joinFaces Q n) (joinChain n ρ) p.2.2)
        (hq : Family.IsKnown (joinFaces Q n) (joinChain n ρ) q.2.2),
        (⟨_, _, F.value _ _ hp⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, F.value _ _ hq⟩ := by
    rintro p _ rfl hp hq
    rfl
  have hh : (joinChain n ρ).whiskerLeft (SimplexCategory.toCat.map (coneIncl n m)).toFunctor ∈
      (joinFaces Q n).obj (op ⦋m + 1⦌) := by
    rw [joinChain_coneIncl]
    exact lastCone_mem ρ
  refine (key (sigma_glue_last t b).symm h (Family.isKnown_push_of_mem hh t)).trans ?_
  refine (F.value_push (coneIncl n m) t _).trans ((F.sigma_value_congr (joinChain_coneIncl ρ) t _
    (fun _ g _ => Subfunctor.map (joinFaces Q n) g.op (lastCone_mem ρ))).trans ?_)
  exact congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
    (F.value_of_mem t _ (lastCone_mem ρ))

/-- A family on the faces extends over the join by values through all the levels, and beyond
them into the cones, that agree with it and absorb its values. -/
theorem exists_join_extension (F : CoherentNerve.Family (joinFaces Q n) obj)
    (φ : ∀ d, (Chains (⟨0⟩ : Level.{v} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d →
      (sHom (obj (.star, 0)) (obj (.star, Fin.last (n + 1)))).obj d)
    (φ_map : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') q,
      φ d' ((Chains _ _).map θ q) = (sHom _ _).map θ (φ d q))
    (φ_known : ∀ d q (h : Family.IsKnown (joinFaces Q n) (starChain Q n) q),
      φ d q = F.value (starChain Q n) q h)
    (φ_comp : ∀ (e : Level.{v} (n + 1)) d (q : (Chains (⟨0⟩ : Level.{v} (n + 1)) e).obj d)
      (u : (Chains e (⟨Fin.last (n + 1)⟩ : Level.{v} (n + 1))).obj d)
      (h₁ : Family.IsKnown (joinFaces Q n) (starChain Q n) q)
      (h₂ : Family.IsKnown (joinFaces Q n) (starChain Q n) u),
      e ≠ ⟨0⟩ → e ≠ ⟨Fin.last (n + 1)⟩ →
        φ d (Chains.comp q u) = sComp (F.value _ q h₁) (F.value _ u h₂))
    (H : ∀ (m : ℕ) (ρ : ComposableArrows Q m) (j : Level.{v} m) d,
      (Chains (cubeVertex n ⟨0⟩) (topVertex n)).obj d →
        (Chains (apex m) (aboveApex m j)).obj d →
          (sHom (obj (.star, 0)) (obj (.of (ρ.obj j.down), Fin.last (n + 1)))).obj d)
    (H_map : ∀ (m : ℕ) ρ j {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') b t,
      H m ρ j d' ((Chains _ _).map θ b) ((Chains _ _).map θ t) =
        (sHom _ _).map θ (H m ρ j d b t))
    (H_comap : ∀ (l m : ℕ) (g : ⦋l⦌ ⟶ ⦋m⦌) (ρ : ComposableArrows Q m) (j : Level.{v} l) d b
      (t : (Chains (apex l) (aboveApex l j)).obj d),
      H m ρ (levelMap g j) d b (Chains.push (coneMap g) t) =
        H l (ρ.whiskerLeft (SimplexCategory.toCat.map g).toFunctor) j d b t)
    (H_comp : ∀ (m : ℕ) ρ (i j : Level.{v} m) d b (t : (Chains (apex m) (aboveApex m i)).obj d)
      (u : (Chains i j).obj d),
      H m ρ j d b (Chains.comp t (Chains.push (aboveApex m) u)) =
        sComp (H m ρ i d b t) (F.app ⟨baseChain n ρ, baseChain_mem ρ⟩ i j d u))
    (H_known : ∀ (m : ℕ) ρ j d b t
      (h : Family.IsKnown (joinFaces Q n) (joinChain n ρ) (glue b t)),
      (⟨_, _, H m ρ j d b t⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, F.value _ _ h⟩)
    (H_through : ∀ (m : ℕ) ρ j (e : Level.{v} (n + 1)) d (q : (Chains ⟨0⟩ e).obj d)
      (b : (Chains (cubeVertex n e) (topVertex n)).obj d)
      (t : (Chains (apex m) (aboveApex m j)).obj d)
      (h₁ : Family.IsKnown (joinFaces Q n) (joinChain n ρ) (Chains.push (levelVertex n m) q))
      (h₂ : Family.IsKnown (joinFaces Q n) (joinChain n ρ) (glue b t)),
      e ≠ ⟨0⟩ → e ≠ ⟨Fin.last (n + 1)⟩ →
      (⟨_, _, H m ρ j d (Chains.comp (Chains.push (cubeVertex n) q) b) t⟩ :
        Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, sComp (F.value _ _ h₁) (F.value _ _ h₂)⟩)
    (H_last : ∀ (m : ℕ) ρ j d (q : (Chains (⟨0⟩ : Level.{v} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d) b t,
      H m ρ j d (Chains.comp (Chains.push (cubeVertex n) q) b) t =
        sComp (φ d q) (F.app ⟨lastCone n ρ, lastCone_mem ρ⟩ (apex m) (aboveApex m j) d t)) :
    ∃ G : CoherentNerve.Family (join Q (n + 1)) obj,
      (∀ (r : ℕ) (x : (join Q (n + 1)).obj (op ⦋r⦌))
        (hx : x.1 ∈ (punctured Q (n + 1)).obj (op ⦋r⦌)) (i j d) (s : (Chains i j).obj d),
          G.app x i j d s = F.app ⟨x.1, hx, x.2⟩ i j d s) ∧
      (∀ d q, G.app ⟨starChain Q n, starChain_mem⟩ ⟨0⟩ ⟨Fin.last (n + 1)⟩ d q = φ d q) ∧
      ∀ (m : ℕ) (ρ : ComposableArrows Q m) j d b t,
        (⟨_, _, G.app ⟨joinChain n ρ, joinChain_mem ρ⟩ _ _ d (glue b t)⟩ :
          Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, H m ρ j d b t⟩ := by
  classical
  let A := joinFaces Q n
  have h0 : (⟨Fin.last (n + 1)⟩ : Level.{v} (n + 1)) ≠ ⟨0⟩ := fun h =>
    Nat.succ_ne_zero n (congrArg (fun a => a.down.val) h)
  have h0' : ∀ a : Level.{v} (n + 1), a ≠ ⟨Fin.last (n + 1)⟩ → ∀ {i d}
      (q : (Chains i a).obj d), (⟨Fin.last (n + 1)⟩ : Level.{v} (n + 1)) ∉ Chains.support q :=
    fun a ha _ _ q h => ha (le_antisymm (Fin.le_last _) (Chains.mem_support_le h))
  -- the diagram on the levels
  let vT : ∀ (a : Level.{v} (n + 1)) d, (Chains (⟨0⟩ : Level.{v} (n + 1)) a).obj d →
      (sHom (obj ((starChain Q n).obj (⟨0⟩ : Level.{v} (n + 1)).down))
        (obj ((starChain Q n).obj a.down))).obj d := fun a d q =>
    if h : a = ⟨Fin.last (n + 1)⟩ then
      sCast rfl (congrArg (fun a : Level.{v} (n + 1) => obj (.star, a.down)) h.symm)
        (φ d (h ▸ q))
    else F.value _ q (isKnown_starChain_of_notMem (h0' a h q))
  have hvT₁ : ∀ d q, vT ⟨Fin.last (n + 1)⟩ d q = φ d q := fun d q => dif_pos rfl
  have hvT₂ : ∀ (a : Level.{v} (n + 1)) d (q : (Chains (⟨0⟩ : Level.{v} (n + 1)) a).obj d),
      a ≠ ⟨Fin.last (n + 1)⟩ → ∀ hq, vT a d q = F.value (starChain Q n) q hq :=
    fun a d q h _ => dif_neg h
  obtain ⟨T, hT₀, hTk⟩ := F.exists_diagram (x := starChain Q n) ⟨0⟩ (fun i => Fin.zero_le i.down)
    (fun s h => isKnown_starChain_of_notMem h)
    (fun d => isKnown_starChain_of_notMem (c := ⟨Fin.last (n + 1)⟩)
      (h0' _ (Ne.symm h0) _))
    vT
    (fun a d d' θ q => by
      by_cases h : a = ⟨Fin.last (n + 1)⟩
      · subst h
        exact (hvT₁ d' _).trans ((φ_map θ q).trans (congrArg _ (hvT₁ d q).symm))
      · exact (hvT₂ a d' _ h _).trans
          ((F.value_map θ q (isKnown_starChain_of_notMem (h0' a h q))).trans
            (congrArg _ (hvT₂ a d q h _).symm)))
    (fun a d q hq => by
      by_cases h : a = ⟨Fin.last (n + 1)⟩
      · subst h
        exact (hvT₁ d q).trans (φ_known d q hq)
      · exact hvT₂ a d q h hq)
    (fun e a d q u hu he => by
      by_cases h : a = ⟨Fin.last (n + 1)⟩
      · subst h
        by_cases he' : e = ⟨Fin.last (n + 1)⟩
        · subst he'
          obtain rfl := Chains.eq_id u
          rw [Chains.comp_id, F.value_id, sComp_id]
        · refine (hvT₁ d _).trans ((φ_comp e d q u
            (isKnown_starChain_of_notMem (h0' e he' q)) hu he he').trans ?_)
          exact congrArg (fun w => sComp w (F.value _ u hu)) (hvT₂ e d q he' _).symm
      · have he' : e ≠ ⟨Fin.last (n + 1)⟩ := fun he' =>
          h (le_antisymm (Fin.le_last _) (he' ▸ Chains.le_of_chain u))
        refine (hvT₂ a d _ h (isKnown_starChain_of_notMem (h0' a h _))).trans
          ((F.value_comp q u _ (isKnown_starChain_of_notMem (h0' e he' q)) hu).trans ?_)
        exact congrArg (fun w => sComp w (F.value _ u hu)) (hvT₂ e d q he' _).symm)
  have hT₁ : ∀ d q, T.app ⟨0⟩ ⟨Fin.last (n + 1)⟩ d q = φ d q := fun d q =>
    (hT₀ _ d q).trans (hvT₁ d q)
  -- the values from the first level on each chain
  have hex : ∀ (m : ℕ) (ρ : ComposableArrows Q m) (j : Level.{v} (n + 1 + (m + 1))),
      ∃ f : ∀ d, (Chains (levelVertex.{v} n m ⟨0⟩) j).obj d →
        (sHom (obj ((joinChain n ρ).obj (levelVertex.{v} n m ⟨0⟩).down))
          (obj ((joinChain n ρ).obj j.down))).obj d,
      (∀ a d (q : (Chains ⟨0⟩ a).obj d) s,
        (⟨_, _, s⟩ : Σ x y : Level.{v} (n + 1 + (m + 1)), (Chains x y).obj d) =
            ⟨_, _, Chains.push (levelVertex n m) q⟩ →
          (⟨_, _, f d s⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, T.app ⟨0⟩ a d q⟩) ∧
      ∀ i d (b : (Chains (cubeVertex n ⟨0⟩) (topVertex n)).obj d)
        (t : (Chains (apex m) (aboveApex m i)).obj d) s,
        (⟨_, _, s⟩ : Σ x y : Level.{v} (n + 1 + (m + 1)), (Chains x y).obj d) =
            ⟨_, _, glue b t⟩ →
          (⟨_, _, f d s⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, H m ρ i d b t⟩ := by
    intro m ρ j
    rcases eq_levelVertex_or_baseVertex j with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨fun d s => sCast (congrArg obj (joinChain_obj_levelVertex ρ (⟨0⟩ : Level.{v} (n + 1))).symm)
        (congrArg obj (joinChain_obj_levelVertex ρ a).symm)
        (T.app ⟨0⟩ a d (Chains.pull (levelEmb n m) s)), fun a' d q s e => ?_,
        fun i d b t s e => (levelVertex_ne_baseVertex a i (congrArg (fun p => p.2.1) e)).elim⟩
      obtain ⟨-, e⟩ := Sigma.mk.inj_iff.1 e
      obtain ⟨ha, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := (levelEmb.{v} n m).injective ha
      obtain rfl := eq_of_heq e
      refine (mk_sCast _ _ _).trans ?_
      rw [show Chains.pull (levelEmb n m) (Chains.push (levelVertex n m) q) = q from
        Chains.pull_push (levelEmb n m) q]
      rfl
    · refine ⟨fun d s => sCast (congrArg obj (joinChain_obj_levelVertex ρ (⟨0⟩ : Level.{v} (n + 1))).symm)
        (congrArg obj (joinChain_obj_baseVertex ρ i).symm)
        (H m ρ i d (levelPart s) (basePart s)),
        fun a d q s e => (levelVertex_ne_baseVertex a i (congrArg (fun p => p.2.1) e).symm).elim,
        fun i' d b t s e => ?_⟩
      obtain ⟨-, e⟩ := Sigma.mk.inj_iff.1 e
      obtain ⟨ha, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := (baseEmb.{v} n m).injective ha
      obtain rfl := eq_of_heq e
      refine (mk_sCast _ _ _).trans ?_
      rw [levelPart_glue, basePart_glue]
  choose v hvL hvB using hex
  have hsplit : ∀ {m} {ρ : ComposableArrows Q m} {j : Level.{v} (n + 1 + (m + 1))} {d}
      (s : (Chains (levelVertex.{v} n m ⟨0⟩) j).obj d),
      (∃ a, ∃ q : (Chains ⟨0⟩ a).obj d, (⟨_, _, s⟩ : Σ x y, (Chains x y).obj d) =
        ⟨_, _, Chains.push (levelVertex n m) q⟩) ∨
      ∃ (i : Level.{v} m) (b : (Chains (cubeVertex n ⟨0⟩) (topVertex n)).obj d)
        (t : (Chains (apex m) (aboveApex m i)).obj d),
        (⟨_, _, s⟩ : Σ x y, (Chains x y).obj d) = ⟨_, _, glue b t⟩ := fun {m ρ j d} s => by
    rcases eq_levelVertex_or_baseVertex j with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨q, hq⟩ := exists_push_levelVertex s
      exact Or.inl ⟨a, q, by rw [hq]⟩
    · exact Or.inr ⟨i, levelPart s, basePart s, by rw [glue_parts]⟩
  -- the diagrams on the chains
  have hD : ∀ (m : ℕ) (ρ : ComposableArrows Q m), ∃ D : Diagram fun i : Level.{v} _ =>
      obj ((joinChain n ρ).obj i.down),
      (∀ j d s, D.app (levelVertex.{v} n m ⟨0⟩) j d s = v m ρ j d s) ∧
        ∀ i j d s (h : Family.IsKnown A (joinChain n ρ) s), D.app i j d s = F.value _ s h := by
    intro m ρ
    refine F.exists_diagram (levelVertex.{v} n m ⟨0⟩) (fun i => Fin.zero_le i.down)
      (fun s h => isKnown_joinChain_of_notMem h)
      (fun d => isKnown_joinChain_of_notMem (c := ⟨Fin.last (n + 1)⟩) ?_) (v m ρ) ?_ ?_ ?_
    · rw [Chains.support_id]
      exact fun h => h0 ((levelEmb.{v} n m).injective h)
    · intro j d d' θ s
      apply eq_of_sigma_eq
      rcases hsplit (ρ := ρ) s with ⟨a, q, e⟩ | ⟨i, b, t, e⟩ <;>
        obtain ⟨-, e⟩ := Sigma.mk.inj_iff.1 e <;>
        obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) <;>
        obtain rfl := eq_of_heq e
      · refine (hvL m ρ _ a d' ((Chains _ _).map θ q) _ (by rw [Chains.push_map])).trans ?_
        rw [T.app_map]
        exact (sigma_map_congr θ (hvL m ρ _ a d q _ rfl)).symm
      · refine (hvB m ρ _ i d' ((Chains _ _).map θ b) ((Chains _ _).map θ t) _
          (by rw [glue_map])).trans ?_
        rw [H_map]
        exact (sigma_map_congr θ (hvB m ρ _ i d b t _ rfl)).symm
    · intro j d s h
      apply eq_of_sigma_eq
      rcases hsplit (ρ := ρ) s with ⟨a, q, e⟩ | ⟨i, b, t, e⟩ <;>
        obtain ⟨-, e⟩ := Sigma.mk.inj_iff.1 e <;>
        obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) <;>
        obtain rfl := eq_of_heq e
      · have h' : Family.IsKnown A (starChain Q n) q := by
          have := (Family.isKnown_push_iff (levelsIncl n m) q).1 h
          rwa [joinChain_levelsIncl] at this
        refine (hvL m ρ _ a d q _ rfl).trans ?_
        rw [hTk _ _ _ q h']
        exact (sigma_value_levels F q h h').symm
      · exact (hvB m ρ _ i d b t _ rfl).trans (H_known m ρ i d b t h)
    · intro e j d s u hu he
      apply eq_of_sigma_eq
      rcases eq_levelVertex_or_baseVertex j with ⟨a, rfl⟩ | ⟨i, rfl⟩
      · rcases eq_levelVertex_or_baseVertex e with ⟨c, rfl⟩ | ⟨c, rfl⟩
        · obtain ⟨q, rfl⟩ := exists_push_levelVertex s
          obtain ⟨w, rfl⟩ := exists_push_levelVertex u
          have hw : Family.IsKnown A (starChain Q n) w := by
            have := (Family.isKnown_push_iff (levelsIncl n m) w).1 hu
            rwa [joinChain_levelsIncl] at this
          refine (hvL m ρ _ a d (Chains.comp q w) _ (by rw [Chains.push_comp])).trans ?_
          rw [T.app_comp, hTk _ _ _ w hw]
          exact sigma_sComp_congr (hvL m ρ _ c d q _ rfl).symm (sigma_value_levels F w hu hw).symm
        · have h := Chains.le_of_chain u
          exact absurd (show n + 2 + c.down.val ≤ a.down.val from h) (by omega)
      · rcases eq_levelVertex_or_baseVertex e with ⟨c, rfl⟩ | ⟨c, rfl⟩
        · obtain ⟨q, rfl⟩ := exists_push_levelVertex s
          have hc : c ≠ ⟨0⟩ := fun h => he (congrArg _ h)
          obtain ⟨b, t, rfl⟩ : ∃ b t, glue b t = u := ⟨_, _, glue_parts u⟩
          refine (hvB m ρ _ i d (Chains.comp (Chains.push (cubeVertex n) q) b) t _
            (by rw [glue_comp_level])).trans ?_
          by_cases hc' : c = ⟨Fin.last (n + 1)⟩
          · subst hc'
            rw [H_last, ← hT₁]
            exact sigma_sComp_congr (hvL m ρ _ _ d q _ rfl).symm
              (sigma_value_lastCone F b t hu).symm
          · have h₁ := isKnown_starChain_of_notMem (Q := Q) (h0' c hc' q)
            have h₂ : Family.IsKnown A (joinChain n ρ) (Chains.push (levelVertex n m) q) := by
              refine (Family.isKnown_push_iff (levelsIncl n m) q).2 ?_
              rwa [joinChain_levelsIncl]
            refine (H_through m ρ i c d q b t h₂ hu hc hc').trans ?_
            refine sigma_sComp_congr ?_ rfl
            refine (sigma_value_levels F q h₂ h₁).trans ?_
            rw [← hTk _ _ _ q h₁]
            exact (hvL m ρ _ c d q _ rfl).symm
        · obtain ⟨b, t, rfl⟩ : ∃ b t, glue b t = s := ⟨_, _, glue_parts s⟩
          obtain ⟨w, rfl⟩ := exists_push_baseVertex u
          refine (hvB m ρ _ i d b (Chains.comp t (Chains.push (aboveApex m) w)) _
            (by rw [glue_comp_base])).trans ?_
          rw [H_comp]
          exact sigma_sComp_congr (hvB m ρ _ c d b t _ rfl).symm (sigma_value_base F w hu).symm
  choose D hDz hDk using hD
  have hDL : ∀ m (ρ : ComposableArrows Q m) i j d (s : (Chains i j).obj d),
      diagramValue (D m ρ) (Chains.push (vertexMap (levelsIncl n m)) s) = diagramValue T s := by
    intro m ρ i j d s
    by_cases hi : i = ⟨0⟩
    · subst hi
      exact (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
        (hDz m ρ _ d _)).trans (hvL m ρ _ j d s _ rfl)
    · have h₁ : Family.IsKnown A (starChain Q n) s := isKnown_starChain_of_notMem (c := ⟨0⟩)
        fun h => hi (le_antisymm (Chains.le_of_mem_support h) (Fin.zero_le _))
      have h₂ : Family.IsKnown A (joinChain n ρ) (Chains.push (levelVertex n m) s) := by
        refine (Family.isKnown_push_iff (levelsIncl n m) s).2 ?_
        rwa [joinChain_levelsIncl]
      simp only [diagramValue]
      rw [hDk m ρ _ _ _ _ h₂, hTk _ _ _ s h₁]
      exact sigma_value_levels F s h₂ h₁
  have hDg : ∀ (l m : ℕ) (g : ⦋l⦌ ⟶ ⦋m⦌) (ρ : ComposableArrows Q m) (i j d)
      (s : (Chains i j).obj d), diagramValue (D m ρ) (Chains.push (vertexMap (joinMap n g)) s) =
        diagramValue (D l (ρ.whiskerLeft (SimplexCategory.toCat.map g).toFunctor)) s := by
    intro l m g ρ i j d s
    let ρ' := ρ.whiskerLeft (SimplexCategory.toCat.map g).toFunctor
    have congr : ∀ {p q : Σ x y : Level.{v} (n + 1 + (m + 1)), (Chains x y).obj d}, p = q →
        diagramValue (D m ρ) p.2.2 = diagramValue (D m ρ) q.2.2 := by
      rintro p _ rfl
      rfl
    by_cases hi : i = levelVertex.{v} n l ⟨0⟩
    · subst hi
      rcases eq_levelVertex_or_baseVertex j with ⟨a, rfl⟩ | ⟨c, rfl⟩
      · obtain ⟨q, rfl⟩ := exists_push_levelVertex s
        have e : vertexMap.{v} (levelsIncl n l ≫ joinMap n g) = vertexMap (levelsIncl n m) :=
          congrArg vertexMap (by
            ext k : 3
            exact Fin.ext (congrArg Fin.val (dif_pos (Nat.lt_succ_iff.1 k.isLt))))
        refine Eq.trans ?_ (hDL l ρ' _ _ d q).symm
        refine Eq.trans ?_ (hDL m ρ _ _ d q)
        rw [Chains.push_push]
        exact congrArg (fun f => diagramValue (D m ρ) (Chains.push f q)) e
      · obtain ⟨b, t, rfl⟩ : ∃ b t, glue b t = s := ⟨_, _, glue_parts s⟩
        refine (congr (sigma_push_joinMap_glue b t g)).trans ?_
        refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
          (hDz m ρ _ d (glue b (Chains.push (coneMap g) t)))).trans ((hvB m ρ _ _ d b
            (Chains.push (coneMap g) t) _ rfl).trans ?_)
        refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
          (H_comap l m g ρ c d b t)).trans ?_
        exact ((congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
          (hDz l ρ' _ d (glue b t))).trans (hvB l ρ' _ c d b t _ rfl)).symm
    · have h₁ : Family.IsKnown A (joinChain n ρ') s := isKnown_joinChain_of_notMem (c := ⟨0⟩)
        fun h => hi (le_antisymm (Chains.le_of_mem_support h) (Fin.zero_le _))
      have h₂ : Family.IsKnown A (joinChain n ρ) (Chains.push (vertexMap (joinMap n g)) s) := by
        refine (Family.isKnown_push_iff (joinMap n g) s).2 ?_
        rwa [joinChain_whiskerLeft]
      simp only [diagramValue]
      rw [hDk m ρ _ _ _ _ h₂, hDk l ρ' _ _ _ s h₁]
      exact (F.value_push (joinMap n g) s h₂).trans
        (F.sigma_value_congr (joinChain_whiskerLeft ρ g) s _ h₁)
  obtain ⟨G, hG, hG'⟩ := exists_join_family F T D hDg hDL
    (fun r h hh i j d s => by
      simp only [diagramValue]
      rw [hTk _ _ _ _ (Family.isKnown_push_of_mem hh s)]
      exact F.sigma_value_push hh s _)
    (fun r m ρ h hh i j d s => by
      simp only [diagramValue]
      rw [hDk m ρ _ _ _ _ (Family.isKnown_push_of_mem hh s)]
      exact F.sigma_value_push hh s _)
  have hnp : ∀ {r : ℕ} {x : ComposableArrows (WithInitial Q × Fin (n + 2)) r},
      (∀ a : Fin (n + 2), ∃ k, x.obj k = (.star, a)) →
        x ∉ (punctured Q (n + 1)).obj (op ⦋r⦌) := fun hx ⟨a, ha⟩ =>
    let ⟨k, hk⟩ := hx a; ha k hk
  refine ⟨G, hG, fun d q => eq_of_sigma_eq ?_, fun m ρ j d b t => ?_⟩
  · rw [← hT₁]
    rcases hG' (n + 1) ⟨starChain Q n, starChain_mem⟩ ⟨0⟩ ⟨Fin.last (n + 1)⟩ d q with
      ⟨hx, -⟩ | ⟨h, hh, hv⟩ | ⟨m, ρ, h, hh, hv⟩
    · exact (hnp (fun a => ⟨a, rfl⟩) hx).elim
    · obtain rfl : h = 𝟙 _ := by
        ext k : 3
        exact (congrArg (fun y : ComposableArrows _ (n + 1) => (y.obj k).2) hh).symm
      refine hv.trans ?_
      exact congrArg (fun p : Σ x y, (Chains x y).obj d => diagramValue T p.2.2)
        (Chains.sigma_push_eq _ q fun _ _ _ => rfl)
    · obtain rfl : h = levelsIncl n m := by
        ext k : 3
        refine Fin.ext ?_
        have hk := congrArg (fun y : ComposableArrows _ (n + 1) => y.obj k) hh
        by_cases hle : (h.toOrderHom k).val ≤ n + 1
        · exact (congrArg (fun p => p.2.val) (hk.trans (joinChain_obj_of_le ρ hle))).symm
        · have hlt : (h.toOrderHom k).val < n + 1 + (m + 1) + 1 := (h.toOrderHom k).isLt
          exact (of_ne_star _ (congrArg Prod.fst (hk.trans (joinChain_obj_of_eq ρ
            (i := ⟨(h.toOrderHom k).val - (n + 2), by omega⟩)
            (show (h.toOrderHom k).val = n + 2 + ((h.toOrderHom k).val - (n + 2)) by
              omega))).symm)).elim
      exact hv.trans (hDL m ρ _ _ d q)
  · refine Eq.trans ?_ ((congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
      (hDz m ρ _ d (glue b t))).trans (hvB m ρ _ j d b t _ rfl))
    rcases hG' _ ⟨joinChain n ρ, joinChain_mem ρ⟩ _ _ d (glue b t) with
      ⟨hx, -⟩ | ⟨h, hh, -⟩ | ⟨m', ρ', h, hh, hv⟩
    · exact (hnp (fun a => ⟨_, joinChain_obj_levelVertex ρ (⟨a⟩ : Level.{v} (n + 1))⟩) hx).elim
    · exact (of_ne_star _ (congrArg Prod.fst ((joinChain_obj_baseVertex ρ j).symm.trans
        (congrArg (fun y : ComposableArrows _ _ => y.obj (baseVertex n m j).down) hh)))).elim
    refine hv.trans ?_
    have hk := fun k => congrArg (fun y : ComposableArrows _ (n + 1 + (m + 1)) => y.obj k) hh
    have hbase : ∀ i : Fin (m + 1),
        n + 2 ≤ (h.toOrderHom ((baseIncl n m).toOrderHom i)).val := fun i => by
      by_contra hlt
      exact (of_ne_star _ (congrArg Prod.fst ((joinChain_obj_baseVertex ρ
        (⟨i⟩ : Level.{v} m)).symm.trans ((hk _).trans
          (joinChain_obj_of_le ρ' (Nat.lt_succ_iff.1 (not_le.1 hlt))))))).elim
    let g : ⦋m⦌ ⟶ ⦋m'⦌ := SimplexCategory.mkHom
      ⟨fun i => ⟨(h.toOrderHom ((baseIncl n m).toOrderHom i)).val - (n + 2), by
          have : (h.toOrderHom ((baseIncl n m).toOrderHom i)).val < n + 1 + (m' + 1) + 1 :=
            (h.toOrderHom ((baseIncl n m).toOrderHom i)).isLt
          omega⟩,
        fun i i' hi => Fin.mk_le_mk.2 (Nat.sub_le_sub_right
          (h.toOrderHom.monotone ((baseIncl n m).toOrderHom.monotone hi)) _)⟩
    have he : h = joinMap n g := by
      ext k : 3
      refine Fin.ext ?_
      rcases eq_levelVertex_or_baseVertex (⟨k⟩ : Level.{v} (n + 1 + (m + 1))) with
        ⟨a, ha⟩ | ⟨i, hi⟩
      · obtain rfl : k = (levelsIncl n m).toOrderHom a.down := congrArg ULift.down ha
        refine Eq.trans ?_ (congrArg Fin.val (dif_pos (Nat.lt_succ_iff.1 a.down.isLt))).symm
        have e := (joinChain_obj_levelVertex ρ a).symm.trans (hk _)
        by_cases hle : (h.toOrderHom ((levelsIncl n m).toOrderHom a.down)).val ≤ n + 1
        · exact (congrArg (fun p => p.2.val) (e.trans (joinChain_obj_of_le ρ' hle))).symm
        · have hlt : (h.toOrderHom ((levelsIncl n m).toOrderHom a.down)).val <
              n + 1 + (m' + 1) + 1 := (h.toOrderHom ((levelsIncl n m).toOrderHom a.down)).isLt
          exact (of_ne_star _ (congrArg Prod.fst (e.trans (joinChain_obj_of_eq ρ'
            (i := ⟨_ - (n + 2), by omega⟩)
            (show (h.toOrderHom ((levelsIncl n m).toOrderHom a.down)).val = n + 2 +
              ((h.toOrderHom ((levelsIncl n m).toOrderHom a.down)).val - (n + 2)) by omega))).symm)).elim
      · obtain rfl : k = (baseIncl n m).toOrderHom i.down := congrArg ULift.down hi
        have hb := hbase i.down
        refine Eq.trans ?_ (congrArg Fin.val
          (dif_neg (show ¬ n + 2 + i.down.val ≤ n + 1 by omega))).symm
        have e : (⟨n + 2 + i.down.val - (n + 2), by omega⟩ : Fin (m + 1)) = i.down :=
          Fin.ext (show n + 2 + i.down.val - (n + 2) = i.down.val by omega)
        refine Eq.trans ?_ (congrArg (fun i => n + 2 + (g.toOrderHom i).val) e).symm
        change (h.toOrderHom ((baseIncl n m).toOrderHom i.down)).val = n + 2 +
          ((h.toOrderHom ((baseIncl n m).toOrderHom i.down)).val - (n + 2))
        omega
    obtain rfl : ρ = ρ'.whiskerLeft (SimplexCategory.toCat.map g).toFunctor :=
      baseChain_injective (hh.trans ((congrArg (fun f => (joinChain n ρ').whiskerLeft
        (SimplexCategory.toCat.map f).toFunctor) he).trans (joinChain_whiskerLeft ρ' g)))
    exact (congrArg (fun f => diagramValue (D m' ρ') (Chains.push (vertexMap f) (glue b t))) he).trans
      (hDg m m' g ρ' _ _ d (glue b t))

end Extension

end InfinityCat.ConeCylinder
